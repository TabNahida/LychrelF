#!/usr/bin/env python3
"""Independent literal arithmetic and cut-rank checks for neutral strips."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402

REPORT = ROOT / "results/atg_carry_cuts.json"


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def expected(m):
    """Coefficients of (1+x^2 y^2+x y^3+x^3 y)^m."""
    counts = {(0, 0): 1}
    for _ in range(m):
        layer = Counter()
        for (i, j), v in counts.items():
            for a, b in ((0, 0), (2, 2), (1, 3), (3, 1)):
                layer[i+a, j+b] += v
        counts = layer
    return counts


def predicted_rank(m, left, right):
    return sum(v for (i, j), v in expected(m).items() if i <= left and j <= right)


def accepted(m, sums, even=False):
    """Ordinary integer columns, using neither the tree nor its edge rule."""
    b = 1 << m
    n, k = b-1, len(sums)
    left = [min(q, n) for q in sums]
    right = [max(0, q-n) for q in reversed(sums)]
    # A_2 or D_2 with k new pairs. The even case has an extra high n.
    w = [1, 0]+left+[n]*(2+int(even))+[n-1, n, 0]+right+[0, 0]
    for _ in range(m):
        size = len(w)
        t = [0]*size
        c = 0
        for i in range(size):
            if ((i == 2 or i == 2+k) and c != 0) or ((i == size-2-k or i == size-2) and c != 1):
                return False
            c, t[size-1-i] = divmod(w[i]+w[size-1-i]+c, b)
        if c:
            return False
        w = t
    if any(w[2+i]+w[-3-i] != n for i in range(k)):
        return False
    # Exact join to D_(k+2) or A_(k+3).
    t = [1, 0]+[n]*(k+3)+[n-1, n]+[0]*(k+3+int(even))

    def value(digits):
        v = 0
        for d in digits:
            v = v*b+d
        return v
    check(value(w)+value(reversed(w)) == value(t), "physical join")
    return True


def exhaustive(m, length):
    """Find ranks from nonzero row supports over any field."""
    alphabet = range((2 << m)-1)
    words = [w for w in product(alphabet, repeat=length) if accepted(m, w)]
    ranks = []
    for i in range(length+1):
        rows = defaultdict(set)
        for w in words:
            rows[w[:i]].add(w[i:])
        supports = {frozenset(s) for s in rows.values()}
        check(sum(map(len, supports)) == len(set().union(*supports)), "overlap")
        ranks.append(len(supports))
        check(len(supports) == predicted_rank(m, i, length-i), "literal rank")
    return dict(m=m, length=length, tested=len(alphabet)**length, accepted=len(words), ranks=ranks)


def selections(m, left, right, mid):
    """Directly test the selected pairs and interior matrix units."""
    n = 4**m
    rows = list(range(n))
    check(set(left) == set(right) == set(rows), "end lists")
    for i, j in product(rows, repeat=2):
        for even in (False, True):
            check(accepted(m, left[i]+right[j], even) == (i == j), "missing identity")
    result = {"identity_entries_both_parities": 2*n*n}
    if m <= 2:
        check(len(mid) == n*n, "missing matrix units")
        for (i, j), word in mid.items():
            for u, v in product(rows, repeat=2):
                check(accepted(m, left[u]+word+right[v]) == ((u, v) == (i, j)), "block unit")
        result["middle_entries"] = n**4
    if m == 1:
        for a, i, j, k, l, d in product(rows, repeat=6):
            w = left[a]+mid[i, j]+mid[k, l]+right[d]
            check(accepted(m, w) == (a == i and j == k and l == d), "triangle restriction")
        result["triangle_entries"] = n**6
    return result


def decode(lines):
    seq = iter(lines.splitlines())
    rows = []
    for m in range(1, 11):
        n = 4**m
        header = next(seq).split()
        check(header[0] == "B" and list(map(int, header[1:])) == [m, n, 2*n-(1 << m)],
              "graph size")
        actual, left, right, mid = {}, {}, {}, {}
        while (line := next(seq)) != "END":
            op, *args = line.split()
            i, j, *data = map(int, args)
            if op == "D":
                check((i, j) not in actual and len(data) == 1, "duplicate distance")
                actual[i, j] = data[0]
            else:
                check(op in ("L", "R", "M") and len(data) == m*(4 if op == "M" else 3)
                      and all(0 <= q <= (2 << m)-2 for q in data), "invalid word")
                if op == "L":
                    check(not i and j not in left, "left index")
                    left[j] = data
                elif op == "R":
                    check(not j and i not in right, "right index")
                    right[i] = data
                else:
                    check((i, j) not in mid, "middle index")
                    mid[i, j] = data
        check(actual == expected(m), "joint distance polynomial")
        check(predicted_rank(m, 3*m-1, 3*m) == n-1, "rank threshold")
        controls = selections(m, left, right, mid) if m <= 3 else {}
        rows.append(dict(m=m, base=1 << m, states=n, edges=2*n-(1 << m),
                         first_full_cut_each_side=3*m, first_uniform_interior=4*m,
                         tested_cpp_matrix_units=n*n if m <= 4 else 0,
                         **controls))
    check(next(seq, None) is None, "unexpected output")
    return rows


def run(bin_dir=None):
    with executable("atg_strips", bin_dir=bin_dir) as exe:
        output = subprocess.check_output([exe], text=True)
    rows = decode(output)
    controls = [exhaustive(m, n) for m, last in ((1, 8), (2, 6), (3, 4)) for n in range(last+1)]
    paths = (Path(__file__), ROOT/"scripts/atg_strips.cpp", ROOT/"scripts/neutral_tree.hpp")
    return dict(inputs={p.name: sha256(p.read_bytes()).hexdigest() for p in paths},
                output_sha256=sha256(output.encode()).hexdigest(), graphs=rows,
                literal_rank=controls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    report = run(args.bin_dir)
    text = json.dumps(report, indent=2)+"\n"
    if args.write:
        REPORT.write_text(text)
    check(REPORT.read_text() == text, "ATG strip audit differs")
    print("Verified", sum(r["states"] for r in report["graphs"]), "vertices,",
          sum(r["tested_cpp_matrix_units"] for r in report["graphs"]), "matrix units and",
          sum(r["tested"] for r in report["literal_rank"]), "literal sum words")
