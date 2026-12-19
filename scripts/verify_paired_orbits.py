#!/usr/bin/env python3
"""Audit the closed-walk orbit graphs and their exact growth bounds."""
import argparse
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf import paired  # noqa: E402
from lychrelf.orbit_blocks import add, edge_labels, family, path_labels  # noqa: E402
from scripts import paired_orbit, verify_power_lift  # noqa: E402
from scripts.native import executable  # noqa: E402

REPORT = ROOT/"results/paired_orbits.json"
JOBS = ((2, 4), (4, 6), (3, 10), (3, 20), (6, 4), (6, 8),
        (9, 5), (9, 10), (11, 6), (11, 12))


def check(test, message):
    if not test:
        raise ValueError(message)


def number(b, word):
    x = 0
    for a in word:
        check(0 <= a < b, "digit")
        x = b*x+a
    return x


def frame_test(f):
    """Check every constant part, its boundary equation and phase recognition."""
    rows = f.frames()
    bits, carries = f.bits, f.carries
    m = paired.modes(bits, 0)
    root = paired.neutral(f.b, m, carries)
    signatures = []
    for i, ((x, a, z, d, y), (alpha, beta)) in enumerate(zip(rows, root, strict=True)):
        check(x and x[0] and x != y[::-1], "palindromic boundary")
        check(a+d == f.b-1 and a in (0, f.b-1), "padding")
        signatures.append((x, len(z) % 2, z, y))
        w = rows[(i+1) % len(bits)][2]
        b = f.b
        check(number(b, z)+number(b, z[::-1])+alpha*b**len(z)+beta ==
              b**int(m[i] == "L")*number(b, w), "center boundary")
        for k in range(3):
            u = x+(a,)*k+z+(d,)*k+y
            X, A, Z, D, Y = rows[(i+1) % len(bits)]
            j = k+int(m[i] == "L")
            v = X+(A,)*j+Z+(D,)*j+Y
            check(number(b, u)+number(b, u[::-1]) == number(b, v), "baseline polynomial")
            check(len(v) == len(u)+int(bits[i]), "length")
    check(signatures.count(signatures[0]) == 1, "ambiguous return to phase zero")
    return len(rows)


def distances(adj):
    d = [-1]*len(adj)
    d[0] = 0
    work = [0]
    for i in work:
        for j in adj[i]:
            if d[j] == -1:
                work.append(j)
                d[j] = d[i]+1
    check(len(work) == len(adj), "disconnected")
    return d


def rotate(row, step):
    step %= len(row)
    return row[step:]+row[:step]


def inspect(f, length, states, adj):
    bits, carries = f.schedule(length)
    modes = paired.modes(bits, 0)
    root = paired.neutral(f.b, modes, carries)
    check(states[0] == root and adj[0][0] == 0, "missing root loop")
    by_state = {v: i for i, v in enumerate(states)}
    check(len(states) == len(by_state) == len(adj), "duplicate cut")
    perm = [by_state[rotate(s, f.period)] for s in states]
    check(sorted(perm) == list(range(len(adj))) and perm[0] == 0, "rotation")
    transpose = [[] for _ in adj]
    for i, row in enumerate(adj):
        check(list(row) == sorted(set(row)) and 0 <= row[0] and row[-1] < len(adj), "bad row")
        check(set(adj[perm[i]]) == {perm[j] for j in row}, "missing rotated edge")
        for mode, (a, d) in zip(modes, states[i], strict=True):
            check(-1 <= a < (f.b if mode == "H" else 1) and
                  (1-f.b if mode == "L" else 0) <= d <= 1, "cut domain")
        for j in row:
            transpose[j].append(i)
            before, after = states[i], states[j]
            label = edge_labels(f.b, modes, before, after)
            # Independent forward choices by trying digits, including all
            # occurrences of buffered extreme digits.
            for h, (mode, cut, target) in enumerate(zip(modes, before, after, strict=True)):
                q = sum(label[h])
                x, y = label[(h+1) % length]
                check((x+y, target, x, y) in paired.local(f.b, mode, cut).get(q, ()),
                      "invalid digit step")
            if i == j == 0:
                check(label == tuple(((f.b-1)*int(carries[k-1]),
                                      (f.b-1)*(1-int(carries[k-1]))) for k in range(length)),
                      "padding label")
    return perm, max(distances(adj)), max(distances(transpose))


def spectral(adj, vector, lower, upper, scale):
    check(0 < lower <= upper <= lower+1 and scale == 10**9, "interval")
    check(len(adj) == len(vector) and min(vector) > 0, "nonpositive eigenvector bound")
    for a, row in zip(vector, adj):
        y = sum(vector[j] for j in row)
        check(lower*a <= y*scale <= upper*a, "spectral inequality")


def coefficients(adj, n, fixed=None):
    paths = [1]+[0]*(len(adj)-1)
    seq = [1]
    for _ in range(n):
        paths = [sum(paths[j] for j in row) if fixed is None or fixed[i] == i else 0
                 for i, row in enumerate(adj)]
        seq.append(paths[0])
    return seq


def graph(lines, b, length):
    header = next(lines)
    tag, base, bits, *fields = header.split()
    f = family(b)
    check((tag, int(base), bits) == ("G", b, f.schedule(length)[0]), "job order")
    n, e, k, iterations, lower, upper, scale = map(int, fields)
    states, adj, vector = [], [], []
    digest = sha256(header.encode())
    for i in range(k):
        line = next(lines)
        digest.update(line.encode())
        a, right = line.split("/")
        pos, state = paired_orbit.cut(a)
        check(pos == i and len(state) == length, "vertex order or period")
        v, *edges = map(int, right.split())
        states.append(state)
        adj.append(edges)
        vector.append(v)
    spectral(adj, vector, lower, upper, scale)
    perm, outward, inward = inspect(f, length, states, adj)
    seq = coefficients(adj, 48)
    h = f.growth
    counts = [w-(seq[i-h] if i >= h else 0) for i, w in enumerate(seq)]
    fixed = seq if perm == list(range(k)) else coefficients(adj, 48, perm)
    r = dict(base=b, core_period=frame_test(f), core_growth=h, seed_length=len(f.seed),
             strip_period=length, join_radius=int(paired_orbit.query(b, length).split()[-1]),
             search_vertices=n, search_edges=e, vertices=k, edges=sum(map(len, adj)),
             max_from_root=outward, max_to_root=inward, fixed_vertices=sum(i == j for i, j in enumerate(perm)),
             lower=lower, upper=upper, scale=scale, iterations=iterations,
             raw_sha256=digest.hexdigest(), paths=seq, representatives=counts,
             fixed_paths=fixed)
    if b == 4:
        r["lift"] = verify_power_lift.verify(states, adj)
    if k <= 60:
        r["cuts"] = [list(sum(s, ())) for s in states]
        r["adjacency"] = adj
    if (b, length) == (6, 8):
        check(seq[13] == 330 and fixed[13] == 322 and seq[:13] == fixed[:13],
              "twisted base-six count")
    return r, states, adj, perm


def literals(exe, b, length, row, states, adj, perm):
    """Pick a nonpadding representative and check it by ordinary addition."""
    f = family(b)
    n = next(i for i, c in enumerate(row["paths"]) if c > 1)
    if (b, length) == (6, 8):
        n = 13
    count = row["representatives"][n]
    z, ids, labels = paired_orbit.select(exe, b, n, count-1, length=length)
    check(z == count and all(j in adj[i] for i, j in zip(ids, ids[1:])), "unranking")
    check(ids == last_path(adj, n), "wrong last path")
    w = f.phase(labels)
    limit = lcm(length, f.period)
    for i in range(limit+1):
        check(w[0] and w != w[::-1] and w == f.phase(labels, i), "literal phase")
        if i == f.period:
            rotated = [states[0]]*f.growth + [states[perm[k]] for k in ids]
            check(w == f.phase(path_labels(f, rotated)), "rotation identity")
        w = add(b, w)
    return dict(pairs=n, rank=count-1, path=ids, last_phase=limit)


def last_path(adj, length):
    """An independent Boolean check on the last unranked path."""
    can = [{0}]
    for _ in range(length):
        can.append({i for i, row in enumerate(adj) if any(j in can[-1] for j in row)})
    seq = [0]
    for k in range(length-1, -1, -1):
        seq.append(max(j for j in adj[seq[-1]] if j in can[k]))
    return tuple(seq)


def run(bin_dir=None):
    rows = []
    with executable("paired_orbits", bin_dir=bin_dir, gmp=True) as exe:
        for b, p in JOBS:
            query = paired_orbit.query(b, p)
            out = subprocess.check_output([exe], input=f"G {query}\n", text=True)
            lines = iter(out.splitlines(keepends=True))
            r, states, adj, perm = graph(lines, b, p)
            check(next(lines, None) is None, "trailing data")
            r["example"] = literals(exe, b, p, r, states, adj, perm)
            rows.append(r)
            print(b, p, r["vertices"], r["edges"], r["lower"], r["upper"], flush=True)
    names = ("lychrelf/paired.py", "lychrelf/ternary.py", "lychrelf/base6.py",
             "lychrelf/orbit_blocks.py", "scripts/paired_graph.hpp", "scripts/paired_orbits.cpp",
             "scripts/paired_orbit.py", "scripts/verify_power_lift.py", "scripts/verify_paired_orbits.py")
    return dict(hashes={f: sha256((ROOT/f).read_bytes()).hexdigest() for f in names}, rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    data = json.dumps(run(args.bin_dir), separators=(",", ":"))+"\n"
    if args.write:
        REPORT.write_text(data)
    check(REPORT.read_text() == data, "orbit report mismatch")
