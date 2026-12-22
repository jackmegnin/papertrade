#!/usr/bin/env python3
"""
+EV paper-trading scanner. PAPER ONLY: it never logs in anywhere and never places a bet.

Each run:
  1. pulls current odds (PropLine free key, one request per sport)
  2. builds a fair price from the sharp markets (Kalshi, Novig, Pinnacle, ProphetX), vig removed
  3. flags prices at your books that beat fair value by MIN_EV to MAX_EV
  4. logs each one to bets.csv as a flat 1-unit paper bet
  5. keeps updating the fair price until the game starts (the "close")
  6. grades finished games and rewrites README.md, which is your dashboard

Needs Python 3.9+ and nothing else. Set the key in the environment: PROPLINE_KEY
Optional phone alerts through the free ntfy app: NTFY_TOPIC
"""
import csv, gzip, json, math, os, re, sys, time, unicodedata
import urllib.error, urllib.parse, urllib.request
from collections import defaultdict
from datetime import datetime, timedelta, timezone

# ------------------------------------------------------------------ settings
MIN_EV = 0.02          # ignore anything smaller: it is mostly noise
MAX_EV = 0.10          # above this it is usually a bad or stale price, not a gift
MAX_ODDS = 3.00        # decimal. 3.00 = +200. Longshots did worst in testing
MIN_SHARPS = 2         # this many sharp markets must price the bet...
MIN_EACH = 0.0         # ...and every one of them must show at least this EV
MAX_SHARP_VIG = 0.05   # skip a sharp market whose two sides add to more than 105%
MIN_LIQUIDITY = 50     # dollars resting at the price, when the exchange reports it
HOURS_AHEAD = 24       # only games starting within this many hours
MIN_MINUTES = 10       # and at least this many minutes away
MAX_PER_GAME = 2       # bets on one game win and lose together, so cap them
CLOSE_WINDOW = 90      # a "close" counts if it was seen within this many minutes of the start
MAX_AGE = 900          # seconds: drop prices the feed has not seen this recently

SHARPS = ["novig", "kalshi", "pinnacle", "prophetx"]                # who sets the fair price
BOOKS = ["draftkings", "fanduel", "betmgm", "betrivers", "fanatics", "hardrock"]   # you bet by hand
EXCHANGES = ["kalshi", "novig", "prophetx"]                          # venues tested after fees

LINES = ["h2h", "spreads", "totals"]
NBA = ["player_points", "player_rebounds", "player_assists", "player_threes"]
NHL = ["player_shots_on_goal", "goalie_saves"]
NFL = ["player_pass_yds", "player_rush_yds", "player_reception_yds", "player_receptions"]
SPORTS = {
    "basketball_nba": LINES + NBA, "basketball_ncaab": LINES, "hockey_nhl": LINES + NHL,
    "football_nfl": LINES + NFL, "football_ncaaf": LINES, "tennis": ["h2h"], "mma_ufc": ["h2h"],
    "soccer_epl": LINES, "soccer_la_liga": LINES, "soccer_serie_a": LINES,
    "soccer_bundesliga": LINES, "soccer_ligue_1": LINES,
}
# box-score stats that settle each prop
STATS = {"player_points": "points", "player_rebounds": "rebounds", "player_assists": "assists",
         "player_threes": "threes", "player_shots_on_goal": "shots_on_goal", "goalie_saves": "saves"}

API = "https://api.prop-line.com/v1"
HERE = os.path.dirname(os.path.abspath(__file__))
BETS, DASH = os.path.join(HERE, "bets.csv"), os.path.join(HERE, "README.md")
FIELDS = ["id", "logged", "start", "sport", "event_id", "game", "market", "pick", "side", "point", "player", "team",
          "book", "kind", "odds", "fair", "ev", "n_sharps", "fair_novig", "fair_kalshi", "fair_pinnacle",
          "fair_prophetx", "lasted", "close_fair", "close_seen", "result", "profit"]


# ------------------------------------------------------------------ helpers
def now():
    return datetime.now(timezone.utc)


def when(s):
    try:
        t = datetime.fromisoformat(str(s).replace("Z", "+00:00"))
        return t if t.tzinfo else t.replace(tzinfo=timezone.utc)
    except (TypeError, ValueError):
        return None


def dec(american):
    """American odds to decimal. None if it is not a real price."""
    try:
        a = float(american)
    except (TypeError, ValueError):
        return None
    if abs(a) < 100:
        return None
    return 1 + a / 100 if a > 0 else 1 + 100 / -a


def amer(d):
    if not d or d <= 1:
        return "-"
    return f"+{round((d - 1) * 100)}" if d >= 2 else f"-{round(100 / (d - 1))}"


def fold(name):
    s = unicodedata.normalize("NFKD", str(name or ""))
    s = "".join(c for c in s if not unicodedata.combining(c)).lower()
    s = re.sub(r"\b(jr|sr|ii|iii|iv)\b", "", re.sub(r"[.'`’]", "", s))
    return " ".join(re.findall(r"[a-z0-9]+", s))


def num(x):
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


def devig(prices):
    """Fair chances from all sides of a market (power method: takes more vig off longshots)."""
    q = [1 / p for p in prices]
    lo, hi = 0.2, 5.0
    for _ in range(60):
        k = (lo + hi) / 2
        if sum(x ** k for x in q) > 1:
            lo = k
        else:
            hi = k
    out = [x ** lo for x in q]
    s = sum(out)
    return [x / s for x in out]


class Feed:
    def __init__(self, key):
        self.key, self.left = key, None

    def get(self, path, **params):
        url = f"{API}{path}" + ("?" + urllib.parse.urlencode(params) if params else "")
        req = urllib.request.Request(url, headers={"X-API-Key": self.key, "User-Agent": "ev-paper/1.0", "Accept-Encoding": "gzip"})
        for attempt in (1, 2):
            try:
                with urllib.request.urlopen(req, timeout=60) as r:
                    self.left = r.headers.get("X-Daily-Remaining", self.left)
                    body = r.read()
                    if r.headers.get("Content-Encoding") == "gzip":
                        body = gzip.decompress(body)
                    return json.loads(body or b"null")
            except urllib.error.HTTPError as e:
                if e.code in (401, 403):
                    raise SystemExit("PropLine rejected the key. Check the PROPLINE_KEY secret.")
                if attempt == 1 and e.code in (429, 500, 502, 503, 504):
                    time.sleep(min(20, int(e.headers.get("Retry-After") or 5)))
                    continue
                raise RuntimeError(f"HTTP {e.code} on {path}")
            except (urllib.error.URLError, TimeoutError) as e:
                if attempt == 1:
                    time.sleep(3)
                    continue
                raise RuntimeError(f"no answer on {path}: {e}")


# ------------------------------------------------------------------ prices
def read_event(ev):
    """{book: {market key: {side: (decimal odds, liquidity)}}}.
    A market key pins down one exact bet: (market, player, team, line). Sides are home, away,
    draw, over, under, so both halves of a market sit together and can be de-vigged."""
    home, away = fold(ev.get("home_team")), fold(ev.get("away_team"))
    out = defaultdict(lambda: defaultdict(dict))
    for bk in ev.get("bookmakers") or []:
        book = bk.get("key")
        for m in bk.get("markets") or []:
            if m.get("suspended_at") or m.get("period"):
                continue                      # off the board, or not the full game
            mk, team = m.get("key"), fold(m.get("team"))
            for o in m.get("outcomes") or []:
                if o.get("suspended_at") or (o.get("payout_multiplier") not in (None, 1, 1.0)):
                    continue
                price = dec(o.get("price"))
                if book in EXCHANGES and o.get("price_after_fees") is not None:
                    net = dec(o.get("price_after_fees"))
                else:
                    net = price
                if not price or not net:
                    continue
                nm, pt = fold(o.get("name")), num(o.get("point"))
                side = o.get("side") if o.get("side") in ("home", "away", "draw") else None
                if nm in ("over", "yes"):
                    side = "over"
                elif nm in ("under", "no"):
                    side = "under"
                elif not side:
                    side = "home" if nm == home else "away" if nm == away else "draw" if nm in ("draw", "tie") else None
                if not side:
                    continue
                if mk == "h2h":
                    key = (mk, "", "", None)
                elif mk == "spreads":
                    if pt is None or side not in ("home", "away"):
                        continue
                    key = (mk, "", "", pt if side == "home" else -pt)      # stored from the home side
                elif mk == "totals":
                    if pt is None or side not in ("over", "under"):
                        continue
                    key = (mk, "", team, pt)
                else:
                    who = fold(o.get("description"))
                    if pt is None or side not in ("over", "under") or not who:
                        continue
                    key = (mk, who, "", pt)
                old = out[book][key].get(side)
                if not old or net > old[1]:
                    out[book][key][side] = (price, net, num(o.get("liquidity")), o.get("description") or "")
    return out


def full_set(sport, key, sides):
    """True only if every possible outcome is priced, otherwise the vig cannot be removed."""
    have = set(sides)
    if key[0] == "h2h":
        return have == ({"home", "away", "draw"} if sport.startswith("soccer") else {"home", "away"})
    return have in ({"home", "away"}, {"over", "under"})


def fair_by_source(sport, board, key, skip=None):
    """{sharp book: {side: fair chance}}"""
    out = {}
    for s in SHARPS:
        sides = board.get(s, {}).get(key)
        if s == skip or not sides or not full_set(sport, key, sides):
            continue
        if any(v[2] is not None and v[2] < MIN_LIQUIDITY for v in sides.values()):
            continue
        names = list(sides)
        vig = sum(1 / sides[n][0] for n in names) - 1
        if not -0.02 <= vig <= MAX_SHARP_VIG:
            continue
        out[s] = dict(zip(names, devig([sides[n][0] for n in names])))
    return out


def find(sport, ev, board):
    found = []
    for book in BOOKS + EXCHANGES:
        kind = "exchange" if book in EXCHANGES else "sportsbook"
        for key, sides in board.get(book, {}).items():
            src = fair_by_source(sport, board, key, skip=book)
            if len(src) < MIN_SHARPS:
                continue
            for side, (_, net, liq, desc) in sides.items():
                each = {s: f[side] for s, f in src.items() if side in f}
                if len(each) < MIN_SHARPS or net > MAX_ODDS or (liq is not None and liq < MIN_LIQUIDITY):
                    continue
                fair = sum(each.values()) / len(each)
                edge = fair * net - 1
                if MIN_EV <= edge <= MAX_EV and min(each.values()) * net - 1 >= MIN_EACH:
                    found.append(dict(sport=sport, ev=ev, key=key, side=side, book=book, kind=kind, odds=net,
                                      fair=fair, edge=edge, each=each, desc=desc))
    found.sort(key=lambda b: -b["edge"])
    return found


def label(ev, key, side, desc):
    mk, who, team, pt = key
    team_name = {"home": ev.get("home_team"), "away": ev.get("away_team"), "draw": "Draw"}.get(side)
    if mk == "h2h":
        return f"{team_name} to win" if side != "draw" else "Draw"
    if mk == "spreads":
        p = pt if side == "home" else -pt
        return f"{team_name} {p:+g}"
    what = mk.replace("player_", "").replace("goalie_", "").replace("_", " ")
    if mk == "totals":
        t = ev.get("home_team") if team == fold(ev.get("home_team")) else ev.get("away_team") if team else ""
        return f"{t + ' ' if t else ''}{side.title()} {pt:g}"
    return f"{desc or who.title()} {side} {pt:g} {what}"


# ------------------------------------------------------------------ log
def load():
    if not os.path.exists(BETS):
        return []
    with open(BETS, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def save(rows):
    tmp = BETS + ".tmp"
    with open(tmp, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, FIELDS, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
    os.replace(tmp, BETS)


def key_of(r):
    return (r["market"], fold(r["player"]), r["team"], num(r["point"]))


def add_bets(rows, found, t):
    """One bet per market in a game, best price first, at most MAX_PER_GAME.
    Sportsbook and exchange bets are counted separately so each gets a fair trial."""
    taken, count = set(), defaultdict(int)
    for r in rows:
        taken.add((r["event_id"], r["kind"], r["market"], fold(r["player"]), r["team"]))
        count[(r["event_id"], r["kind"])] += 1
    new = []
    for b in found:
        e, (mk, who, team, pt) = b["ev"], b["key"]
        eid = str(e.get("id"))
        tag = (eid, b["kind"], mk, who, team)
        if tag in taken or count[(eid, b["kind"])] >= MAX_PER_GAME:
            continue
        taken.add(tag)
        count[(eid, b["kind"])] += 1
        r = dict.fromkeys(FIELDS, "")
        r.update(id=f"{eid}-{b['kind'][0]}-{mk}-{who.replace(' ', '_')}-{team.replace(' ', '_')}",
                 logged=t.isoformat(timespec="seconds"), start=e.get("commence_time"), sport=b["sport"], event_id=eid,
                 game=f"{e.get('away_team')} @ {e.get('home_team')}", market=mk,
                 pick=label(e, b["key"], b["side"], b["desc"]), side=b["side"], point="" if pt is None else pt,
                 player=b["desc"] or who, team=team, book=b["book"], kind=b["kind"], odds=round(b["odds"], 4),
                 fair=round(b["fair"], 5), ev=round(b["edge"], 5), n_sharps=len(b["each"]))
        for s, p in b["each"].items():
            r["fair_" + s] = round(p, 5)
        rows.append(r)
        new.append(r)
    return new


def update_open(rows, sport, eid, board, t):
    for r in rows:
        if r["event_id"] != eid or r["sport"] != sport or r["result"] or when(r["start"]) <= t:
            continue
        key = key_of(r)
        src = fair_by_source(sport, board, key, skip=r["book"])
        each = [f[r["side"]] for f in src.values() if r["side"] in f]
        if each:
            r["close_fair"], r["close_seen"] = round(sum(each) / len(each), 5), t.isoformat(timespec="seconds")
        if not r["lasted"] and t - when(r["logged"]) > timedelta(minutes=5):
            here = board.get(r["book"], {}).get(key, {}).get(r["side"])
            r["lasted"] = "yes" if here and here[1] >= float(r["odds"]) - 0.005 else "no"


# ------------------------------------------------------------------ results
def settle(r, value, line=None):
    if value is None:
        return None
    if line is None:
        return "win" if value > 0 else "loss"
    if value == line:
        return "push"
    over = value > line
    return "win" if over == (r["side"] in ("over", "cover")) else "loss"


def grade_game(r, g):
    h, a = num(g.get("home_score")), num(g.get("away_score"))
    if h is None or a is None:
        return None
    if r["market"] == "h2h":
        won = "home" if h > a else "away" if a > h else "draw"
        if won == "draw" and not r["sport"].startswith("soccer"):
            return "push" if r["sport"].startswith("football") else None
        return "win" if r["side"] == won else "loss"
    if r["market"] == "spreads":
        m = h - a + float(r["point"])            # home side's margin after the spread
        return "push" if m == 0 else "win" if (m > 0) == (r["side"] == "home") else "loss"
    if r["market"] == "totals":
        total = h + a if not r["team"] else h if r["team"] == fold(g.get("home_team")) else a
        return settle(r, total, float(r["point"]))
    return None


def grade(rows, feed, t, errors):
    due = [r for r in rows if not r["result"] and when(r["start"]) < t - timedelta(hours=2)]
    box = {}
    for sport in sorted({r["sport"] for r in due}):
        try:
            games = {str(g.get("id")): g for g in feed.get(f"/sports/{sport}/scores", days_from=4) or []}
        except RuntimeError as e:
            errors.append(str(e))
            continue
        for r in [x for x in due if x["sport"] == sport]:
            g = games.get(r["event_id"], {})
            st, res = g.get("status"), None
            if st in ("cancelled", "postponed"):
                res = "void"
            elif st == "final":
                if r["market"] in LINES:
                    res = grade_game(r, g)
                elif r["market"] in STATS:
                    if r["event_id"] not in box and len(box) < 25:
                        try:
                            box[r["event_id"]] = (feed.get(f"/sports/{sport}/events/{r['event_id']}/stats") or {}).get("stats") or []
                        except RuntimeError as e:
                            box[r["event_id"]] = []
                            errors.append(str(e))
                    mine = [s for s in box.get(r["event_id"], []) if s.get("stat_type") == STATS[r["market"]]]
                    hit = [num(s.get("stat_value")) for s in mine if fold(s.get("player_name")) == fold(r["player"])]
                    if hit:
                        res = settle(r, hit[0], float(r["point"]))
            if not res and when(r["start"]) < t - timedelta(days=4):
                res = "ungraded"                 # still counts for closing value, not for profit
            if res:
                r["result"] = res
                r["profit"] = {"win": round(float(r["odds"]) - 1, 4), "loss": -1, "push": 0, "void": 0}.get(res, "")


# ------------------------------------------------------------------ dashboard
def clv(r):
    """How much the price you took beat the last fair price before the start."""
    c, seen, st = num(r["close_fair"]), when(r["close_seen"]), when(r["start"])
    if c is None or not seen or st - seen > timedelta(minutes=CLOSE_WINDOW) or r["result"] == "void":
        return None
    return c * float(r["odds"]) - 1


def spread(pairs):
    """Mean and 95% range. Bets on the same game are treated as one lump, not as separate luck."""
    g = defaultdict(list)
    for eid, v in pairs:
        g[eid].append(v)
    n = sum(map(len, g.values()))
    if not n:
        return None
    mean = sum(map(sum, g.values())) / n
    if len(g) < 10:
        return n, mean, None
    k = len(g)
    se = math.sqrt(sum((sum(v) - mean * len(v)) ** 2 for v in g.values()) * k / (k - 1)) / n
    return n, mean, 1.96 * se


def show(s):
    if not s:
        return "-"
    return f"{s[1]:+.1%}" + (f" ({s[1] - s[2]:+.1%} to {s[1] + s[2]:+.1%})" if s[2] is not None else "")


def table(title, rows, groups):
    out = [f"\n### {title}\n", "| | Bets | Beat the close by | Profit per $1 bet |", "|---|---|---|---|"]
    for name, test in groups:
        b = [r for r in rows if test(r)]
        if b:
            c = spread([(r["event_id"], clv(r)) for r in b if clv(r) is not None])
            p = spread([(r["event_id"], float(r["profit"])) for r in b if r["result"] in ("win", "loss", "push")])
            out.append(f"| {name} | {len(b)} | {show(c)} | {show(p)} |")
    return out if len(out) > 3 else []


def verdict(rows):
    c = spread([(r["event_id"], clv(r)) for r in rows if clv(r) is not None])
    n = c[0] if c else 0
    if n < 300:
        return f"**Too early to judge.** {n} of 300 bets have a closing price."
    if c[2] is not None and c[1] - c[2] > 0.01:
        return "**Passing.** Beating the close by more than 1% even at the low end of the range."
    if c[2] is not None and c[1] + c[2] < 0.01:
        return "**Failing.** Not beating the close by enough to matter. Stop or change the rules."
    return "**Unclear.** Keep paper trading."


def last_graded():
    try:
        with open(DASH, encoding="utf-8") as f:
            m = re.search(r"<!-- graded (\S+) -->", f.read())
        return when(m.group(1)) if m else None
    except FileNotFoundError:
        return None


def eastern():
    try:
        from zoneinfo import ZoneInfo
        return ZoneInfo("America/New_York")
    except Exception:
        return timezone(timedelta(hours=-5))


def dashboard(rows, t, feed_left, errors, graded):
    et = eastern()
    out = ["# +EV paper trading", "", f"Updated {t.astimezone(et):%a %b %d, %I:%M %p} ET. Paper only: nothing is ever bet.", ""]
    books = [r for r in rows if r["kind"] == "sportsbook"]
    exch = [r for r in rows if r["kind"] == "exchange"]
    out += ["## Verdict", "", f"- Sportsbooks (placed by hand): {verdict(books)}",
            f"- Exchanges (automation allowed): {verdict(exch)}", ""]
    live = sorted((r for r in rows if when(r["start"]) > t), key=lambda r: r["start"])
    out += ["## Open plays", ""]
    if live:
        out += ["Skip the bet if the price is now worse than **Worst OK**.", "",
                "| Start (ET) | Pick | Book | Odds | Worst OK | Edge |", "|---|---|---|---|---|---|"]
        for r in live[:40]:
            f = num(r["close_fair"]) or float(r["fair"])
            out.append(f"| {when(r['start']).astimezone(et):%a %I:%M %p} | {r['pick']}<br>{r['game']} | {r['book']} | "
                       f"{amer(float(r['odds']))} | {amer((1 + MIN_EV) / f)} | {float(r['ev']):.1%} |")
    else:
        out.append("None right now.")
    if rows:
        out += ["\n## Scoreboard", "", "Ranges are 95%. Trust *beat the close* first: profit stays noisy for thousands of bets."]
        out += table("Overall", rows, [("Sportsbooks", lambda r: r["kind"] == "sportsbook"), ("Exchanges", lambda r: r["kind"] == "exchange")])
        out += table("Which edge size is best", books, [(f"{a}-{b}%", lambda r, a=a, b=b: a / 100 <= float(r["ev"]) < b / 100 + (b == 10) * 1e-9)
                                                        for a, b in ((2, 3), (3, 5), (5, 8), (8, 10))])
        out += table("By book", rows, [(b, lambda r, b=b: r["book"] == b and r["kind"] == "sportsbook") for b in BOOKS]
                     + [(b + " (exchange)", lambda r, b=b: r["book"] == b and r["kind"] == "exchange") for b in EXCHANGES])
        out += table("By sport", books, [(s, lambda r, s=s: r["sport"] == s) for s in SPORTS])
        out += table("By bet type", books, [("Game lines", lambda r: r["market"] in LINES),
                                            ("Props, over", lambda r: r["market"] not in LINES and r["side"] == "over"),
                                            ("Props, under", lambda r: r["market"] not in LINES and r["side"] == "under")])
        out += table("By odds", books, [("Under -150", lambda r: float(r["odds"]) < 1.667), ("-150 to +100", lambda r: 1.667 <= float(r["odds"]) < 2),
                                        ("+100 to +200", lambda r: float(r["odds"]) >= 2)])
        out += table("If only one sharp market set the fair price (its own edge 2%+)", books,
                     [(s, lambda r, s=s: (num(r["fair_" + s]) or 0) * float(r["odds"]) - 1 >= MIN_EV) for s in SHARPS])
        seen = [r["lasted"] for r in books if r["lasted"]]
        if seen:
            out += ["", f"Price still there at the next check: **{seen.count('yes') / len(seen):.0%}** of {len(seen)}. A low number means the edge is hard to catch by hand."]
    out += ["", "---", f"Feed requests left today: {feed_left or '?'}"]
    if errors:
        out += ["", "Problems on the last run:"] + [f"- {e}" for e in errors[:8]]
    out += ["", f"<!-- graded {graded.isoformat(timespec='seconds')} -->"]
    with open(DASH, "w", encoding="utf-8") as f:
        f.write("\n".join(out) + "\n")


def alert(new):
    topic = os.environ.get("NTFY_TOPIC", "").strip()
    if not topic or not new:
        return
    text = "\n".join(f"{r['book']}: {r['pick']} {amer(float(r['odds']))} (worst OK {amer((1 + MIN_EV) / float(r['fair']))})" for r in new[:8])
    try:
        urllib.request.urlopen(urllib.request.Request("https://ntfy.sh/" + urllib.parse.quote(topic), data=text.encode(),
                                                      headers={"Title": f"{len(new)} new paper plays"}), timeout=15)
    except (urllib.error.URLError, TimeoutError):
        pass


# ------------------------------------------------------------------ run
def main(feed=None, t=None):
    key = os.environ.get("PROPLINE_KEY", "").strip()
    if not feed and not key:
        raise SystemExit("Add your free key first: a secret named PROPLINE_KEY.")
    feed, t = feed or Feed(key), t or now()
    rows, errors, new = load(), [], []
    want = ",".join(dict.fromkeys(SHARPS + BOOKS + EXCHANGES))
    for sport, markets in SPORTS.items():
        try:
            events = feed.get(f"/sports/{sport}/odds", markets=",".join(markets), bookmakers=want,
                              includeFees="true", max_age=MAX_AGE) or []
        except RuntimeError as e:
            errors.append(str(e))
            continue
        found = []
        for ev in events:
            st = when(ev.get("commence_time"))
            if not st or ev.get("live") or st <= t:
                continue
            board = read_event(ev)
            update_open(rows, sport, str(ev.get("id")), board, t)
            if timedelta(minutes=MIN_MINUTES) <= st - t <= timedelta(hours=HOURS_AHEAD):
                found += find(sport, ev, board)
        new += add_bets(rows, found, t)
    # results change slowly, so look every 4 hours to save requests
    last = last_graded()
    if not last or t - last >= timedelta(hours=4) or "--grade" in sys.argv:
        grade(rows, feed, t, errors)
        last = t
    save(rows)
    dashboard(rows, t, feed.left, errors, last)
    alert([r for r in new if r["kind"] == "sportsbook"])
    print(f"{len(new)} new, {len(rows)} total, {feed.left} requests left, {len(errors)} problems")
    for e in errors:
        print("  ", e)
    if errors and len(errors) >= len(SPORTS):
        raise SystemExit("Every request failed.")


if __name__ == "__main__":
    main()
