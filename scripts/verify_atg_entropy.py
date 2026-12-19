#!/usr/bin/env python3
"""Check carry entropies and regular subsets independently in raw carry coordinates."""
import argparse
from hashlib import sha256
import json
from math import fsum, log2, sqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts.verify_neutral_tree import direct  # noqa: E402

REPORT = ROOT / "results/atg_entropy.json"
SCALE = 10**6


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def micro(*values):
    return tuple(round(x*SCALE) for x in values)


def entropy(probs):
    return fsum(-p*log2(p) for p in probs if p)


def exact_model(m):
    rho = 1.0
    probs = []
    for _ in range(m):
        rho = (rho+sqrt(rho*rho+4))/2
        probs.append(1/(1+rho*rho))
    h = fsum(entropy([p, 1-p]) for p in probs)
    return rho, m+h, h, fsum(probs), 0.0


def raw_rows(m):
    """Solve the two literal digit inequalities, without the push/pop coordinates."""
    b = 1 << m
    rows = []
    for i in range(b*b):
        row = [(b*e+c, w, (q-b+1) % 2) for (e, c), q, w in direct(b, m, *divmod(i, b))]
        check(len(row) == len({j for j, _, _ in row}), "parallel arcs")
        check(sum(t for _, _, t in row) == 1, "identifying transitions")
        rows.append(row)
    return rows


def perron(rows):
    x = [1.0]*len(rows)
    for k in range(2000):
        y = [fsum(w*x[j] for j, w in row) for row in rows]
        scale = max(y)
        if k % 10 == 9:
            ratios = [a/b for a, b in zip(y, x)]
            lo, hi = min(ratios), max(ratios)
            if hi-lo < 5e-14*hi:
                return (lo+hi)/2, x
        x = [v/scale for v in y]
    raise ArithmeticError("no numerical convergence")


def weighted_model(m, rows):
    b = 1 << m
    adj = [[(j, w) for j, w, _ in row] for row in rows]
    transposed = [[] for _ in adj]
    for i, row in enumerate(adj):
        for j, w in row:
            transposed[j].append((i, w))
    lam, right = perron(adj)
    other, left = perron(transposed)
    check(abs(lam-other) < 1e-10, "left/right disagreement")
    s = fsum(u*v for u, v in zip(left, right))
    pi = [u*v/s for u, v in zip(left, right)]
    marginal = [fsum(pi[i:i+b]) for i in range(0, b*b, b)]
    mean = fsum((e ^ (e >> 1)).bit_count()*p for e, p in enumerate(marginal))
    ray = fsum(sqrt(pi[i]*pi[j]) for i, row in enumerate(adj) for j, _ in row)
    rho = exact_model(m)[0]
    check(lam/b-1e-10 <= ray <= rho+1e-10, "Perron defect")
    return lam, entropy(pi), entropy(marginal), mean, rho-ray


def square(mat):
    columns = list(zip(*mat))
    return [[sum(a*b for a, b in zip(row, col)) for col in columns] for row in mat]


def block_checks(rows, pairs):
    """Power by squaring in Python integers. The C++ routine extends one letter at a time."""
    n = len(rows)
    full, deleted = ([[0]*n for _ in rows] for _ in range(2))
    for i, row in enumerate(rows):
        for j, w, last in row:
            full[i][j] = w if pairs else 1
            if not last:
                deleted[i][j] = full[i][j]
    for power in range(1, 8):
        full, deleted = square(full), square(deleted)
        length = 2**power
        if length < 32:
            continue
        scale = 1 << (length//8)
        u = [1+scale*row[0]//full[0][0] for row in full]
        v = [1+scale*x//full[0][0] for x in full[0]]
        c = min((full[i][j]-deleted[i][j])//(a*b)
                for i, a in enumerate(u) for j, b in enumerate(v))
        paths = sum(map(sum, full))
        selected = c*sum(u)*sum(v)
        check(0 < selected <= paths, "empty or oversized regular set")
        yield length, c, paths, selected


def decode(text):
    lines = iter(text.splitlines())
    out, regular = [], []
    for m in range(1, 11):
        raw = raw_rows(m) if m <= 5 else None
        for pairs in (False, True):
            tag, *nums = next(lines).split()
            a, mode, size, edges, *data = map(int, nums)
            check(tag == "E" and (a, mode, size, edges) == (m, pairs, 4**m, 2*4**m-2**m),
                  "wrong graph")
            lam, full, subset, mean, defect = data
            check(0 < subset <= m*SCALE and subset <= full <= m*SCALE+subset+1
                  and 0 <= mean <= m*SCALE and defect >= 0, "entropy range")
            if not pairs:
                check(tuple(data) == micro(*exact_model(m)), "unweighted formula")
            else:
                if raw is not None:
                    check(tuple(data) == micro(*weighted_model(m, raw)), f"weighted m={m}")
                check(lam <= (1 << m)*(out[-1]["lambda_micro"]-defect+2), "energy bound")
            out.append(dict(m=m, alphabet="pairs" if pairs else "sums", states=size, arcs=edges,
                            lambda_micro=lam, entropy_microbits=full, subset_microbits=subset,
                            mean_subset_size_micro=mean, defect_micro=defect))
        if m <= 3:
            for pairs in (False, True):
                for row in block_checks(raw, pairs):
                    tag, *nums = next(lines).split()
                    check(tag == "M" and tuple(map(int, nums)) == (m, pairs, *row),
                          "regular counts")
                    length, c, total, selected = row
                    regular.append(dict(m=m, alphabet="pairs" if pairs else "sums", length=length,
                                        coefficient=c, paths=total, selected=selected))
    check(next(lines, None) is None, "unexpected rows")
    return out, regular


def run(bin_dir=None):
    with executable("atg_entropy", bin_dir=bin_dir, gmp=True) as exe:
        rows, regular = decode(subprocess.check_output([exe], text=True))
    sources = ["scripts/" + name for name in ("verify_atg_entropy.py", "verify_neutral_tree.py",
                                              "atg_entropy.cpp", "neutral_tree.hpp")]
    return dict(inputs={name: sha256((ROOT / name).read_bytes()).hexdigest() for name in sources},
                numerical_scale=SCALE, numerical_values_are_certified_intervals=False,
                python_replay_max_m=dict(sums=10, pairs=5, exact_integer_counts=3),
                numerical=rows, exact_block_sizes=regular)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    result = run(args.bin_dir)
    data = json.dumps(result, indent=2) + "\n"
    if args.write:
        REPORT.write_text(data)
    check(data == REPORT.read_text(), "entropy report mismatch")
    print("Checked 20 numerical rows and 18 exact block-size controls")
