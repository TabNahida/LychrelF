"""Width gains near one half and the remaining decimal palindrome phases."""

from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_periods as periods  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_deficit_lean.json"
REPORT = ROOT / "results/decimal_deficit.json"
MODULES = (
    "CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "MiddleDigits", "MiddleFlat",
    "MiddleGrowth", "MiddleDefect", "MiddleBound", "MaximumWord", "MaximumFactor", "MaximumTime",
    "MaximumSplit", "MaximumCross", "GuardColumns", "GuardStep", "GuardReference", "GuardTime",
    "GuardFirst", "GuardCopy", "CopyColumns", "GaugeColumns", "GaugeTrace", "GaugeLeading",
    "HexLiteral", "GaugeGrowth", "GaugeWords", "GaugeOrbit", "DeficitCost", "DeficitRank",
    "DeficitPeriod", "DeficitFinite", "DeficitShape", "LookTen", "MarkerHit", "LookPal",
    "RunCertificate", "PowerBases", "PowerAncestors", "PowerCount", "EvenEntrance",
    "PositiveSteps", "DeficitVisit", "DecimalDeficit", "DeficitNeighbour", "DeficitLimit",
)
KEYS = tuple("DecimalRead.Deficit."+name for name in (
    "numbers", "balance", "data", "triple", "all", "twelve", "eleven", "periodicTax", "rotate",
    "count", "isolated", "tested", "cycle.total", "fromStep", "finiteShape", "oneDeficit",
    "freeBlock", "zeroDeficit", "evenCheck", "hitCost", "sharpHit", "zeroTail",
    "across",
    "restrictPeriod", "longPeriod", "closeToHalf", "beforeBreak",
    "notAlone", "twoForHit", "sparseTail", "stopsPaying", "permanent", "doubleGain",
    "recurring", "limit_iff", "limitTail", "escape",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


PLAN = ROOT / "results/decimal_deficit_windows.json"
PRICE = (0, 0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 2, 2, 3)
LIMIT = 981


def outer(n):
    s = str(n)
    return int(s[0])+int(s[-1])


def test_example(n, length=12):
    """Independent integer reversal, including overlapping pairs and trailing zeroes."""
    y = n
    z = []
    for _ in range(length):
        x = y
        y = x+int(str(x)[::-1])
        z.append(1-2*(len(str(y))-len(str(x)))+PRICE[outer(x)]-PRICE[outer(y)])
    check(set(z) <= {0, 1}, "nonbinary payment")
    check(sum(z)+2*(len(str(y))-len(str(n))) == length+PRICE[outer(n)]-PRICE[outer(y)],
          "width balance")
    return z


def payments():
    pairs = []
    for a in range(1, 19):
        for h in (0, 1):
            high = str(a+h)
            b = int(high[0])+a%10
            z = 1+PRICE[a]-PRICE[b]-2*(len(high)-1)
            check(z in (0, 1), "illegal price")
            if z:
                pairs.append([a, b])
    check(pairs == [[1, 2], [1, 3], [2, 5], [4, 8], [6, 12], [7, 14]], "departures")
    check(outer(300169) == 12 and 8300+38 == 8338, "examples")
    for n in (300169, 8300):
        check(test_example(n) == [0]*11+[1], "eleven free additions")
    return pairs


def short(threads, rerun):
    """A word of deficit one cannot be a proper power. Its deficit would be divisible."""
    table = json.loads(periods.REPORT.read_text())["short"]
    plan = json.loads(periods.PLAN.read_text())
    if rerun:
        check(periods.windows(plan, threads) == table, "short checks changed")
    jobs = periods.plans(plan)
    check(plan["left"] == 118 and table["window"] == 355, "small margins")
    words = [w for w in periods.runs(plan)[1] if len(w) <= 12 and len(w)-2*w.count("1") == 1]
    check(words == ["0000111", "001010101", "00010010111"], "short deficit one")
    for w in words:
        check([p for p, *_ in jobs[w]] == list(range(len(w))), "open phase")
    return words


def word(p):
    check(p > 0 and p%2 == 1, "positive odd period expected")
    return "0"+"01"*(p//2)


def jobs(data):
    check(list(data) == [str(p) for p in range(13, 122, 2)], "missing case")
    tests, n = {}, 0
    for key, row in data.items():
        k = int(key)
        a, b, depth, cuts = row
        w = word(k)
        tests[w] = [periods.one_window(0, a, b, depth, cuts)]
        if k == 121:
            # The same 242 letters occur around the double zero in every odd period >= 121.
            check((a, b) == (120, 121), "isolated double zero")
            check("".join(w[i%k] for i in range(-a, b+1)) == "01"*60+"0"+"01"*60+"0",
                  "isolated phase")
            continue
        # Align the window centre at a multiple of k in a word starting at the double zero.
        # Before this rotation the original interval may have lost k-1 letters.
        centre = (a+k-1)//k*k
        n = max(n, centre+b+k)
    check(n == LIMIT, "wrong bound on the middle periods")
    return tests


def compute(threads, rerun):
    data = json.loads(PLAN.read_text())
    tests = jobs(data)
    words = short(threads, rerun)
    if rerun:
        count, fingerprint = periods.open_checks(tests, threads, False)
        check(count == len(tests), "incomplete replay")
    else:
        fingerprint = json.loads(REPORT.read_text())["layer_counts_sha256"]
    return dict(price=list(PRICE[1:]), positive=payments(), short=words, earlier=118, later=236,
                middle_bound=LIMIT, middle_cases=len(tests)-1, long_start=121,
                isolated_letters=242, max_columns=max(row[2] for row in data.values()),
                plan_sha256=sha256(PLAN.read_bytes()).hexdigest(), layer_counts_sha256=fingerprint)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--threads", type=int, default=3)
    parser.add_argument("--windows", action="store_true", help="run both finite graph checks")
    parser.add_argument("--lean", action="store_true", help="replay the formal statements")
    parser.add_argument("--write", action="store_true", help="update both reports after full replay")
    args = parser.parse_args()
    check(1 <= args.threads <= 64, "thread count")
    data = compute(args.threads, args.windows or args.write)
    store(REPORT, data, args.write)
    if args.lean or args.write:
        with TemporaryDirectory() as tmp:
            replay(args.write, Path(tmp))
    print("Deficit one leaves", ", ".join(data["short"]), "up to rotation.")
    if not (args.windows or args.write):
        print("Used saved layer checks. Pass --windows for the native replay.")


if __name__ == "__main__":
    main()
