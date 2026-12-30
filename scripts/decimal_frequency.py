"""Uniform decimal frequency. Rebuild the price tree and compare two graph proofs.

The default check is small. The --native option runs the two C++ traversals
sequentially. The Lean certificates cover the mathematical implications
and the sharp examples, separately from the large finite enumeration.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as bounds, decimal_reset as reset  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/decimal_frequency.json"
GUARD = ROOT / "results/decimal_guard_100m.json"
PROOF = ROOT / "results/decimal_frequency_lean.json"
MODULES = reset.MODULES[:reset.MODULES.index("ResetEvent")+1] + (
    "SignalMirror", "StripPadded", "StreakGraph", "StreakGate", "StreakBudget",
)
KEYS = tuple("DecimalStreak."+s for s in (
    "decimal", "strict", "inclusive", "sharp", "necessary", "slopes", "after",
    "general", "at_price", "start", "balance", "trim", "lift", "cell", "valid",
    "correct", "equivalent", "high_bit", "forced", "output_even",
)) + ("Middle.full_high", "DecimalStrip.full_cell")


def lean(write):
    from scripts import proof_replay as pr
    with TemporaryDirectory() as d:
        result = pr.verify(Path(d), MODULES, list(KEYS))
        result["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                            for m in MODULES}
        store(PROOF, result, write)
        print("Replayed", result["declarations_checked"], "declarations.", flush=True)


def rules():
    """All extensions, computed from ordinary decimal remainders."""
    for mark in (0, 1):
        for grow in (0, 1):
            for saved in range(10 if grow else 1):
                for c in (0, 1):
                    for q in range(19):
                        carry, low = divmod(q+c, 10)
                        for inner in (0, 1):
                            e, digit = divmod(q+inner, 10)
                            high = saved if grow else digit
                            if not mark or high == low:
                                yield (mark, grow, saved, c, e, q, high+low,
                                       digit if grow else 0, carry, inner)


def columns():
    """Read the original sums out of each integer, including past its width."""
    legal = set(rules())
    check(len(legal) == 950, "extension count")
    count = 0
    for x in range(1, 10001):
        a = str(x)
        y = str(x+int(a[::-1]))
        k = len(a)
        q = [int(i)+int(j) for i, j in zip(a, reversed(a))]+[0, 0, 0]
        c = [0]
        for digit in q:
            c.append((digit+c[-1])//10)
        e = [0]*(k+4)
        for j in reversed(range(k)):
            e[j] = (q[j]+e[j+1])//10
        grow, marked = len(y)-k, int(y == y[::-1])
        high, low = list(map(int, y))+[0]*4, list(map(int, y[::-1]))+[0]*4
        for j in range(k+3):
            point = (marked, grow, grow*high[j], c[j], e[j], q[j], high[j]+low[j],
                     grow*high[j+1], c[j+1], e[j+1])
            check(point in legal, "padded column")
            count += 1
    return count


def check_rules(output):
    observed = [tuple(map(int, row.split())) for row in output.splitlines()]
    check(sorted(observed) == sorted(rules()), "C++ cut equation discrepancy")


def read(line, tag, count):
    first, *row = line.split()
    check(first == tag and len(row) == count, "unexpected "+tag+" format")
    values = list(map(int, row))
    check(min(values) >= 0, "negative count")
    return values


def compare(fast, audit):
    """Different constructions at layer 0. Every retained count must agree."""
    result = {}
    layers = []
    stage = ""
    for x, y in zip(fast.splitlines(), audit.splitlines(), strict=True):
        name = x.split()[0]
        if name == "layer":
            d, left, right, n, m, v, e, top = read(x, "layer", 8)
            k, cost, a, b, w, z, peak = read(y, "audit", 7)
            check(stage and (d, left, v, e, top) == (k, cost, w, z, peak)
                  and left == right, "different core")
            if stage == "general" and d == 0:
                check(n == 2*result["core"][0] and a <= n and b <= m, "dense move IDs")
                result["dense_moves"] = [a, b]
            else:
                check((n, m) == (a, b), "different column expansion")
            check(v <= n and e <= m and (not layers or layers[-1][-1] <= top),
                  "layer accounting")
            layers.append([d, left, n, m, v, e, top])
            continue
        check(x == y, "different "+name+" records")
        if name == "tree":
            result["tree"] = read(x, name, 4)
        elif name == "peak":
            result["peak"] = read(x, name, 5)
            stage = "from_103"
            result[stage] = layers
        elif name == "core":
            check(stage == "from_103", "missing peak")
            result["core"] = read(x, name, 2)
            layers = []
            stage = "general"
            result[stage] = layers
        elif name == "bound":
            result["max_tight_hits"], = read(x, name, 1)
        else:
            raise ValueError("unknown record")
    validate(result)
    return result


def validate(result):
    for name, start, stop, limit in [("from_103", 3, 14, 59), ("general", 4, 19, 22)]:
        rows = result[name]
        check([r[0] for r in rows] == [0, *range(start, stop+1)], name+" columns")
        check(rows[-1][4:6] == [0, 0] and max(r[-1] for r in rows) <= limit, name+" bound")
    check(result["max_tight_hits"] == 22 and result["general"][-1][-1] == 22, "budget")
    initial, count, last, at29, most = result["peak"]
    check(initial and count and last <= 101 and at29 <= 11 and most <= 12, "peak")
    check(result["tree"][:2] == [30382985, 546893730], "wrong tree")


def previous(row, targets):
    """All predecessors obeying the cut, growth and first mismatch."""
    m, run, pivot, bit, gain, pos = row
    j = m-run-1
    check(0 <= j < m <= 7 and 0 <= pivot <= 18 and pivot != 9
          and bit in (0, 1) and gain in (0, 1) and 0 <= pos < m, "cut")
    check(targets and all(pos < len(r) <= m for r in targets), "successor width")

    def extend(q, low, high, saved, r):
        i = len(q)
        if i == m:
            yield q
            return
        if i == j and low != bit:
            return
        choices = range(int(i == 0), 19) if i < j else (pivot if i == j else 9,)
        for d in choices:
            c, y = divmod(d+low, 10)
            for inner in (0, 1):
                e, x = divmod(d+inner, 10)
                digit = saved if gain else x
                if high != e or (i <= pos and (digit == y) != (i < pos)):
                    continue
                if i < len(r) and digit+y != r[i]:
                    continue
                yield from extend(q+(d,), c, inner, x, r)
    return {q for r in targets for q in extend((), 0, gain, 1, r) if q[0]}


def anchor(guard, price=None):
    """Recover a leaf of price 38 nine steps before the end of the guard."""
    data = guard["second"]["suffix"]
    rows = data["steps"]
    check(guard["through"] == 100_733_730 and len(rows) == 9 and
          len(data["last_sums"]) == guard["second"]["fixed_pairs"] == 5, "guard suffix")
    targets = {tuple(data["last_sums"])}
    counts = []
    for row in reversed(rows):
        targets = previous(row, targets)
        counts.append(len(targets))
    check(targets == {(2, 14, 14, 13, 4, 15, 13)}, "unknown guarded prefix")
    q, = targets
    if price is not None:
        check(bounds.prefix_price(price, q) == 38, "guard price")
    return dict(step=guard["through"]-len(rows), sums=list(q), price=38, counts=counts,
                through=guard["through"], intercept=23*(38+len(rows))+22)


def native(folder, threads):
    raw, price = folder/"hints.bin", folder/"price.bin"
    known = json.loads((bounds.RESULT/"density.json").read_text())
    check(bounds.digest(bounds.XZ) == known["archive"], "packed tree archive")
    bounds.expand(bounds.XZ, raw)
    check(bounds.digest(raw) == known["packed"], "tree hints")
    bounds.reduce_tree("unpack", 11, raw, price)
    check(bounds.digest(price) == {s: known[s] for s in ("sha256", "bytes")}, "unpacked tree")
    anchor(json.loads(GUARD.read_text()), price.read_bytes())
    env = dict(os.environ, OMP_NUM_THREADS=str(threads), OMP_WAIT_POLICY="PASSIVE")
    check_rules(subprocess.check_output([bounds.ENGINE/"audit_decimal_streak", "rules"],
                                        text=True, env=env))
    runs = []
    for program in ("decimal_streak", "audit_decimal_streak"):
        print("Running", program, flush=True)
        with price.open("rb") as src:
            runs.append(subprocess.check_output([bounds.ENGINE/program], stdin=src,
                                                text=True, env=env))
    return compare(*runs)


def report(data):
    validate(data)
    n = data["max_tight_hits"]+1
    q, c = 11*n+1, 103*n+11
    sharp = bounds.examples()
    check(q*len(sharp["10000"]) == 18*n+c and q*len(sharp["10001"]) == 17*n+c+n,
          "intercept examples")
    # Each price drop on a marked tight action is ten. A shortest block
    # with n tight hits starts at price >=10 and ends at price <=93.
    history = 11*n+93-10
    check(11*n < q and history == 336, "strict rate or local obstruction")
    return dict(rate=[n, q], intercept=c, inclusive_intercept=c+n,
                price_word_length=history, examples=sharp,
                guard=anchor(json.loads(GUARD.read_text())),
                verified_padded_columns=columns(), extension_choices=len(set(rules())),
                layers=["columns", "threshold", "proposed_vertices", "proposed_edges",
                        "retained_vertices", "retained_edges", "max_removed_score"],
                finite=data)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", action="store_true", help="rebuild and compare both graphs")
    ap.add_argument("--lean", action="store_true", help="check the general proofs and examples")
    ap.add_argument("--write", action="store_true", help="save the requested full checks")
    ap.add_argument("--threads", type=int, default=6)
    args = ap.parse_args()
    check(args.threads >= 1, "thread count")
    if args.lean:
        lean(args.write)
        if not args.native:
            return
    check(not args.write or args.native, "--write requires a replay")
    if args.native:
        with TemporaryDirectory() as d:
            data = native(Path(d), args.threads)
    else:
        data = json.loads(REPORT.read_text())["finite"]
    info = report(data)
    store(REPORT, info, args.write)
    print("Density at most", *info["rate"], "with intercepts",
          info["intercept"], info["inclusive_intercept"])


if __name__ == "__main__":
    main()
