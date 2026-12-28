"""Sharp decimal bound and exact counts of one- and two-step ancestors.

A normal run checks small inputs. --long accepts the directory created
by decimal_orbit.py --long --keep; the full CPU transcript is checked
against the stored fingerprint before using its last number.
"""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
import json
from math import gcd, prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_orbit as orbit, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/decimal_ancestry.json"
MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary", "ImagePairs",
           "DecimalFibonacci", "DecimalPairStep", "DecimalLifts", "DecimalBranching",
           "DecimalAttained", "DecimalAncestry", "DecimalMaximum")
KEYS = ["DecimalAncestor."+s for s in (
    "upper", "attainable", "validExamples", "attain", "widthPreserving", "complete",
    "sameProfile", "peelStep", "buildStep", "even", "odd", "fullEven", "fullOdd")]
LEAN = ROOT/"results/decimal_ancestry_lean.json"


def native(words):
    process = subprocess.run([orbit.db.ENGINE / "decimal_ancestry"],
                             input="\n".join(words)+"\n", capture_output=True, text=True)
    check(process.returncode == 0, "ancestry calculation failed: "+process.stderr[-180:])
    result = [line.split() for line in process.stdout.splitlines()]
    check(len(result) == len(words) and all(len(row) == 4 for row in result), "row count")
    return result


@cache
def edges(s, first=False):
    """Try the *intermediate* digits, solving back for the source sum."""
    out = []
    for x in range(int(first), 10):
        y = s-x
        if not 0 <= y <= 9:
            continue
        for i in range(4):
            for j in range(4):
                r = 10*(i//2)+x-j//2
                if r+(i%2) != 10*(j%2)+y:
                    continue
                weight = sum(0 <= r-a <= 9 for a in range(int(first), 10))
                if weight:
                    out.append((i, j, weight, r))
    return out


def combine(factors):
    a = [p**k for p, k in factors.items() if p != 1]
    while len(a) > 1:
        a = [prod(a[i:i+2]) for i in range(0, len(a), 2)]
    return prod(a)


def literal(x):
    """Two different linear counts, normalized at 17-pair intervals."""
    n = len(x)
    ways, divs = Counter(), [Counter(), Counter()]
    v = [[1, 0, 0, 0], [1, 0, 0, 0]]
    for i in range(n//2):
        s = int(x[i])+int(x[-1-i])
        ways[min(s+1-int(not i), 19-s)] += 1
        w = [[0]*4, [0]*4]
        for j, k, mult, _ in edges(s, not i):
            w[0][k] += v[0][j]
            w[1][k] += v[1][j]*mult
        v = w
        if i%17 == 0:
            for d, a in zip(divs, v):
                g = gcd(*a)
                if g > 1:
                    d[g] += 1
                    for j in range(4):
                        a[j] //= g
    for d, a in zip(divs, v):
        if n%2:
            center = int(x[n//2])
            total = sum(a[i] for i in range(4)
                        if any(2*b+i%2 == center+10*(i//2)
                               for b in range(int(n == 1), 10)))
        else:
            total = a[0]+a[3]
        d[total] += 1
    m = combine(ways)
    a, b = map(combine, divs)
    return m, a, m-a, b


@cache
def ten(k):
    return 10**k


def integer(text):
    """Balanced conversion, without changing Python's decimal safety limit."""
    if len(text) <= 500:
        return int(text)
    k = len(text)//2
    return integer(text[:-k])*ten(k)+integer(text[-k:])


def direct(width):
    def step(i):
        return i+int(str(i)[::-1])
    r = range(10**(width-1), 10**width)
    ancestors = Counter(map(step, r))
    reached = Counter(step(y) for y in r if y in ancestors)
    two = Counter(step(step(i)) for i in r if step(i) in r)
    return {str(y): (ancestors[n], reached[n], ancestors[n]-reached[n], two[n])
            for y in r for n in [step(y)]}


def maximum(n):
    a, b = 0, 1
    for _ in range(n//2):
        a, b = b, a+b
    return (b+1)//2 if n%2 else max(1, b-a)


def witness(n, center):
    if n <= 2:
        return "2" if n == 1 else "99"
    h = n//2
    return "9"*h+(str(center) if n%2 else "")+"0"*(h-1)+"8"


def controls():
    for n in range(1, 5):
        expected = direct(n)
        data = native(list(expected))
        for (y, row), counts in zip(expected.items(), data, strict=True):
            check(row == tuple(map(int, counts)) == literal(y), "direct count at "+y)
        check(max(q[1] for q in expected.values()) == maximum(n), "small maximum")
    for n in range(1, 121):
        words = [witness(n, d) for d in (0, 1)]
        counts = native(words)
        check([literal(w) for w in words] == [tuple(map(int, r)) for r in counts], "examples")
        check(max(int(r[1]) for r in counts) == maximum(n), "sharpness at width "+str(n))


def identify(text):
    check(text[0] != '0' and text.isascii() and text.isdigit(), "bad positive count")
    return dict(digits=len(text), first=text[:32], sha256=orbit.digest(text))


def case(text, t):
    _, _, w, _ = orbit.parse(text, t)
    r = json.loads(orbit.REPORT.read_text())["trajectories"][orbit.LENGTHS.index(t)]
    check(orbit.report(text, t) == r, "different 196 transcript")
    s = [int(x)+int(y) for x, y in zip(w[:2], reversed(w))]
    check(s == ([18, 11] if t == 1_000_000 else [17, 14]), "different outer sums")
    paths = [(0, [])]
    for i, q in enumerate(s):
        paths = [(d, a+[v]) for j, a in paths for c, d, _, v in edges(q, i == 0) if j == c]
    check(paths and any(v%2 for v in s) and all(any(v%2 for v in a) for _, a in paths),
          "missing nonpalindrome witness")
    counts, = native([w])
    check(literal(w) == tuple(map(integer, counts)), "independent arithmetic")
    return dict(step=t, width=len(w), outer_sums=s, previous_sums=[a for _, a in paths],
                endpoint_sha256=r["integer_sha256"],
                parents=identify(counts[0]), reached=identify(counts[1]),
                roots=identify(counts[2]), two_steps=identify(counts[3]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--long", type=Path, metavar="TRANSCRIPT_DIR")
    parser.add_argument("--formal", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    controls()
    print("Verified all widths through 4 and sharp examples through 120.")
    if args.long:
        rows = [case((args.long/f"decimal_orbit-{t}.txt").read_text(), t)
                for t in orbit.LENGTHS]
        store(REPORT, rows, args.write)
        print("Checked exact one- and two-step counts.")
    if args.formal:
        with TemporaryDirectory() as folder:
            proof = proof_replay.verify(Path(folder), MODULES, KEYS)
        inputs = [Path("formal")/(name+".lean") for name in MODULES]
        proof["inputs"] = {str(p): proof_replay.replay.digest(ROOT/p) for p in inputs}
        store(LEAN, proof, args.write)
        print("Verified", proof["declarations_checked"], "declarations.")


if __name__ == "__main__":
    main()
