"""Verify the propagation and periodicity theorems for neutral decimal cuts."""
from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_laps as laps, decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_reset_lean.json"
MODULES = (
    "SignalBound", "SignalBlock", "CodedLychrel", "EndpointGrowth", "DyadicGrowth",
    "Ordinary", "MiddleDigits", "MiddleFlat", "MiddleGrowth", "StripStep",
    "SignalGates", "StripChain", "StripDigits", "SignalOrbit", "ResetDigit",
    "ResetSecond", "ResetEvent", "ResetPass", "ResetPrefix", "ResetFinite",
    "ResetResidue", "ResetAnchor", "ResetTight", "DecimalReset", "SignalUnits",
    "SignalLift", "SignalSwap", "SignalPrimes", "SignalMirror", "DecimalSignal",
    "SignalAddress", "SignalEncode", "SignalParity", "SignalUpper", "SignalFold",
    "DecimalHidden", "StripMerge", "DecimalStrip", "RunCertificate", "EndAgreement",
    "StripRead", "SignalRead", "SignalExamples", "ResetStop", "ResetWitness",
)
KEYS = tuple("DecimalReset."+name for name in (
    "common_period", "ray", "split", "spreading", "forward", "next_cut", "force",
    "trigger", "tight", "switch", "locked", "firstColumn", "blocks", "uniform",
    "sampled", "omit_ends", "after_gain", "stable", "residue", "periodic",
    "exact_future", "determines", "value", "finite", "obligatory", "stop", "test_ok",
    "first_79", "first_80", "first_81", "second_79", "second_80", "second_81",
))


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


REPORT = ROOT/"results/decimal_reset.json"
ON = "10011101"
OFF = "10001101"
# Closed time intervals. After an interval is shortened the endpoints
# are unconstrained, so infeasibility still implies the original bound.
RANGES = ((0, 318),)*5+(
    (1, 315), (1, 305), (3, 292), (8, 270), (15, 252), (15, 252),
    (15, 242), (15, 242),
)


def outside(q):
    """Unique possible next outer digits conditional on neutrality."""
    j = len(q)
    m = 10**j
    v = sum(a*10**i for i, a in enumerate(q))
    f = sum(a*10**i for i, a in enumerate(reversed(q)))
    c, low = divmod(v, m)
    d = 1 if f+1 < m+c else 10
    h, r = divmod(f+1, d)
    h -= c
    if r or not m//10 <= h < m:
        return None
    high = str(h)
    low = str(low).zfill(j)
    z = tuple(int(a)+int(b) for a, b in zip(high, reversed(low), strict=True))
    check((int(high)+int(low[::-1])+1-(d+1)*(h+c)) % 11 == 0, "residue")
    return d, c, high, low, z


def small(x, j):
    g, c, q, r = "", "", [], []
    start = x
    for _ in range(8):
        y = signal.advance(x)
        d = 10**(len(y)-len(x))
        a, b = signal.gate(x, y, d, j)
        check(a == d*b-1, "neutrality")
        g += str(int(d == 10))
        c += str(b)
        s = laps.sums(x.encode(), j+2)
        z = tuple(laps.sums(y.encode(), j))
        check(outside(s[:j]) == (d, b, y[:j], y[-j:], z), "wrong output")
        q.append(s[j])
        r.append(s[j+1])
        x = y
    return dict(start=start, j=j, growth=g, carry=c, q=q, r=r)


def first(growth, carry):
    """First column with no nine at any time, including the last layer."""
    here = set(range(19))-{9}
    result = []
    for g, b in zip(growth, carry, strict=True):
        d, c = 10**int(g), int(b)
        moves = laps.choices((d, d*c-1, c))
        arcs = [(q, y, label) for q in here for y, label in moves[q] if y != 9]
        here = {y for _, y, _ in arcs}
        if not here:
            return None
        result.append(arcs)
    for t in reversed(range(len(result))):
        result[t] = [e for e in result[t] if e[1] in here]
        here = {q for q, _, _ in result[t]}
    return result


def obstruction(growth, carry, intervals):
    """Prove that the first input pair must hit nine by the end."""
    lo, hi = 0, len(growth)
    graph = first(growth, carry)
    sizes = []
    for i, (a, b) in enumerate(intervals, 1):
        check(lo <= a < b <= hi, "interval")
        if i > 1:
            graph = laps.lift(graph, a-lo, b-lo)
        else:
            graph = graph[a:b] if graph else None
        check(graph is not None, "obstruction earlier than claimed")
        lo, hi = a, b
        sizes.append([a, b, sum(len({u for u, _, _ in level}) for level in graph) +
                      len({v for _, v, _ in graph[-1]})])
    check(graph is not None and laps.lift(graph, 0, hi-lo) is None,
          "inner columns did not rule out the path")
    return dict(columns=len(sizes)+1, retained=sizes)


def maximum(row, j):
    """The real orbit attains this length. The two sums at the next
    step contradict even the exterior equations with free inner digits.
    """
    x = row["start"]
    q = tuple(laps.sums(x.encode(), j))
    n = 106+2*(j-79)
    signals = ""
    for _ in range(n):
        y = signal.advance(x)
        d = 10**(len(y)-len(x))
        a, c = signal.gate(x, y, d, j)
        check(a == d*c-1, "lost neutral cut")
        nxt = tuple(laps.sums(y.encode(), j))
        check(outside(q) == (d, c, y[:j], y[-j:], nxt), "exterior prediction")
        signals += str(c)
        x, q = y, nxt
    check(signals[:106] == row["history"], "wrong 106-step tape")
    check(q[0] >= 10 and q[-1] != 9 and outside(q) is None, "extra step possible")
    return dict(key=row["key"], j=j, maximum=n, extra=signals[106:],
                leading=q[0], trailing=q[-1])


def evaluate():
    yes = small("99279990000450020001", 7)
    no = small("906999017001001", 6)
    check(yes["growth"] == no["growth"] == "10000101" and
          yes["carry"] == ON and no["carry"] == OFF and
          yes["q"] == [5, 15, 10, 0, 1, 4, 14, 9] and no["q"][-1] == 2, "tightness")
    pair = signal.observed()
    a, b = [item["history"] for item in pair]
    g = signal.W*2
    check(g[48:56] == yes["growth"] and a[48:56] == OFF and b[48:56] == ON, "words")
    return dict(trigger=yes, changed_bit=no, growth=g, alpha=a, beta=b,
                triple=obstruction(g*3, a*3, RANGES),
                sharp=[maximum(row, j) for row in pair for j in (79, 80, 81)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    store(REPORT, evaluate(), args.write)
    print("Checked the trigger, a 14-column exclusion and six sharp lifetimes.", flush=True)
    if args.lean:
        with TemporaryDirectory() as work:
            replay(args.write, Path(work))


if __name__ == "__main__":
    main()
