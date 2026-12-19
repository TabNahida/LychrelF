#!/usr/bin/env python3
"""Reconstruct each support intersection and check the native Perron and spectral diagnostics."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from math import copysign, fsum, isfinite, log2, sqrt
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_orbit, verify_orbit_tensor as cuts, verify_paired_orbits as walks  # noqa: E402
from scripts.native import executable  # noqa: E402

REPORT = ROOT/"results/orbit_entropy.json"


def check(test, message):
    if not test:
        raise ValueError(message)


def entropy(probs):
    return fsum(-p*log2(p) for p in probs if p > 0)


def verify_weights(graph, supports, weights, row):
    check(len(supports) == len(weights) and all(x > 0 for x in weights), "missing Perron coordinate")
    index = {s: i for i, s in enumerate(supports)}
    image = [0.0]*len(weights)
    for src, x in zip(supports, weights, strict=True):
        for dest in cuts.forward(graph, src):
            image[index[dest]] += x
    ratios = [y/x for x, y in zip(weights, image)]
    check(max(ratios)-min(ratios) < 5e-12 and min(ratios)*row["scale"] >= row["lower"]-0.01
          and max(ratios)*row["scale"] <= row["upper"]+0.01, "incorrect support eigenvector")


def tridiagonal(a):
    """Householder reduction, independent of the native Jacobi rotations."""
    d, off2 = [], []
    while len(a) > 1:
        d.append(a[0][0])
        v = a[0][1:]
        a = [row[1:] for row in a[1:]]
        t = fsum(x*x for x in v)
        off2.append(t)
        if not t:
            continue
        v[0] += copysign(sqrt(t), v[0])
        n = sqrt(fsum(x*x for x in v))
        v = [x/n for x in v]
        w = [2*fsum(x*y for x, y in zip(row, v)) for row in a]
        c = fsum(x*y for x, y in zip(w, v))
        w = [x-c*y for x, y in zip(w, v)]
        for i in range(len(v)):
            for j in range(i+1):
                a[i][j] = a[j][i] = a[i][j] - w[i]*v[j] - v[i]*w[j]
    d.append(a[0][0])
    return d, off2


def verify_spectrum(gram, values):
    check(len(values) == len(gram) and all(0 <= x <= 1+1e-12 for x in values), "spectrum domain")
    check(abs(fsum(values)-1) < 2e-12, "spectrum mass")
    if len(values) == 1:
        check(abs(gram[0][0]-1) < 1e-12, "rank-one component")
        return
    diag, off = tridiagonal(gram)

    def below(x):
        pivot = diag[0]-x
        count = int(pivot <= 0)
        for val, sq in zip(diag[1:], off):
            pivot = val-x-sq/(pivot or -1.e-200)
            count += pivot <= 0
        return count

    for i, value in enumerate(sorted(values)):
        check(below(value-1e-11) <= i < below(value+1e-11), "Sturm count")


def check_component(rows, cols, edges, probs, values):
    blocks = rows if len(rows) < len(cols) else cols
    vectors = {i: {} for i in blocks}
    for i, j, _ in edges:
        u, v = (i, j) if blocks is rows else (j, i)
        vectors[u][v] = sqrt(probs[i, j])
    vectors = list(vectors.values())
    gram = [[fsum(x*right.get(j, 0) for j, x in left.items()) for right in vectors]
            for left in vectors]
    verify_spectrum(gram, values)


def components(left, right, size):
    incidence = [[] for _ in range(size)]
    for j, states in enumerate(right):
        for v in states:
            incidence[v].append(j)
    adj = [[(j, v) for v in states for j in incidence[v]] for states in left]
    back = [[] for _ in right]
    for i, row in enumerate(adj):
        check(row and len(row) == len({j for j, v in row}), "ambiguous intersection")
        for j, v in row:
            back[j].append(i)
    check(all(back), "missing right support")
    seen = set()
    for i in range(len(left)):
        if i in seen:
            continue
        rows, cols, edges = [i], set(), []
        seen.add(i)
        for u in rows:
            for j, v in adj[u]:
                edges.append((u, j, v))
                if j not in cols:
                    cols.add(j)
                    for k in back[j]:
                        if k not in seen:
                            rows.append(k)
                            seen.add(k)
        yield rows, cols, edges


def rect_entropy(edges, probs):
    # Three disjoint rectangle partitions. Choose the least entropy per component.
    neighbors = [defaultdict(set), defaultdict(set)]
    for i, j, _ in edges:
        neighbors[0][i].add(j)
        neighbors[1][j].add(i)
    groups = [defaultdict(float) for _ in range(3)]
    for i, j, v in edges:
        groups[0][frozenset(neighbors[0][i])] += probs[i, j]
        groups[1][frozenset(neighbors[1][j])] += probs[i, j]
        groups[2][v] += probs[i, j]
    return min(entropy(weights.values()) for weights in groups)


def read_row(lines, key):
    tag, *xs = next(lines).split()
    values = list(map(float, xs))
    check(tag == key and all(map(isfinite, values)), "invalid floating-point row")
    return values


def review(g, reverse, left, right, output, row, ref):
    lines = iter(output.splitlines())
    a, b = read_row(lines, "L"), read_row(lines, "R")
    verify_weights(g, left, a, row)
    verify_weights(reverse, right, b, row)
    pieces = list(components(left, right, len(g)))
    check(sum(len(es) for _, _, es in pieces) == ref["nonzero"], "support mismatch")
    mass = [fsum(a[i]*b[j] for i, j, _ in es) for _, _, es in pieces]
    total = fsum(mass)
    terms = []
    rectangles = 0
    for (rows, cols, edges), m in zip(pieces, mass):
        probs = {(i, j): a[i]*b[j]/m for i, j, _ in edges}
        p, q = defaultdict(float), defaultdict(float)
        for (i, j), value in probs.items():
            p[i] += value
            q[j] += value
        values = read_row(lines, "S")
        check_component(rows, cols, edges, probs, values)
        rectangles += len(edges) == len(rows)*len(cols)
        mutual = entropy(p.values())+entropy(q.values())-entropy(probs.values())
        terms.append((m/total, mutual, entropy(values), rect_entropy(edges, probs)))
    check(next(lines, None) is None, "trailing data")
    common = entropy(m/total for m in mass)
    info, spectral, upper = [common + fsum(t[0]*t[j] for t in terms) for j in range(1, 4)]
    check(common-1e-9 <= info <= spectral+1e-9 and spectral <= upper+1e-9, "entropy comparisons")
    return dict(base=row["base"], strip_period=row["strip_period"], exact_rank=ref["rank"],
                components=len(pieces), rectangles=rectangles,
                common_microbits=round(common*10**6), mutual_microbits=round(info*10**6),
                spectral_microbits=round(spectral*10**6), partition_microbits=round(upper*10**6))


def run(bin_dir=None, raw=None):
    source = json.loads(walks.REPORT.read_text())
    exact = json.loads(cuts.REPORT.read_text())
    for files in (source["hashes"], exact["hashes"]):
        for file, digest in files.items():
            check(sha256((ROOT/file).read_bytes()).hexdigest() == digest, "old graph source")
    rows = []
    with executable("orbit_entropy", bin_dir=bin_dir) as entropy_exe, \
            executable("orbit_tensor", bin_dir=bin_dir) as tensor, \
            executable("paired_orbits", bin_dir=bin_dir, gmp=True) as graph:
        for row, ref in zip(source["rows"], exact["rows"], strict=True):
            b, length = row["base"], row["strip_period"]
            if raw is None:
                query = paired_orbit.query(b, length)
                text = subprocess.check_output([graph], input=f"G {query}\n", text=True)
            else:
                text = (raw/f"orbit-{b}-{length}").read_text()
            g, reverse, payload = cuts.literal_graph(text, row)
            proof = subprocess.check_output([tensor], input=payload, text=True)
            check(sha256(proof.encode()).hexdigest() == ref["proof_sha256"], "unbound support")
            left, right = [[tuple(map(int, s.split()[1:])) for s in proof.splitlines() if s[0] == k]
                           for k in "LR"]
            data = payload + f"{len(left)} {len(right)}\n" + "".join(
                f"{len(v)} " + " ".join(map(str, v)) + "\n" for v in left+right)
            answer = subprocess.check_output([entropy_exe], input=data, text=True)
            result = review(g, reverse, left, right, answer, row, ref)
            print(*result.values(), flush=True)
            rows.append(result)
    files = [cuts.REPORT, ROOT/"scripts/orbit_entropy.cpp", Path(__file__)]
    return dict(inputs={str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in files},
                entropy_unit="microbit", certified_numerical_intervals=False, rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--raw", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = json.dumps(run(args.bin_dir, args.raw), indent=2) + "\n"
    if args.write:
        REPORT.write_text(text)
    check(REPORT.read_text() == text, "orbit entropy report mismatch")
