#!/usr/bin/env python3
"""Check literal orbit membership ranks, anchor words and ATG reductions."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.orbit_blocks import edge_labels, family, lift  # noqa: E402
from lychrelf.paired import modes  # noqa: E402
from scripts import paired_orbit, verify_paired_orbits  # noqa: E402
from scripts.native import executable  # noqa: E402

REPORT = ROOT/"results/orbit_tensor.json"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def literal_graph(text, row):
    check(sha256(text.encode()).hexdigest() == row["raw_sha256"], "graph binding")
    b, length = row["base"], row["strip_period"]
    s = family(b)
    pattern = modes(s.schedule(length)[0], 0)
    states, adj = [], []
    for line in text.splitlines()[1:]:
        front, back = line.split("/")
        i, state = paired_orbit.cut(front)
        check(i == len(states), "cut index")
        states.append(state)
        adj.append(list(map(int, back.split()[1:])))
    g, reverse = [[] for _ in adj], [[] for _ in adj]
    payload = [f"{len(adj)} {row['edges']}"]
    for i, edges in enumerate(adj):
        for j in edges:
            x, y = edge_labels(b, pattern, states[i], states[j])[0]
            if b == 4:
                # The L formula is affine. Its value at 8 checks the
                # slope, since integrality as a polynomial and the formula
                # at 4 are already proved in verify_power_lift.py.
                big = edge_labels(8, modes(family(8).bits, 0),
                                  lift(states[i], 3), lift(states[j], 3))[0]
                check(big == tuple(d+4 if d >= 2 else d for d in (x, y)), "lift labels")
            label = b*x+y
            g[i].append((j, label))
            reverse[j].append((i, label))
            payload.append(f"{i} {j} {label}")
    return g, reverse, "\n".join(payload)+"\n"


def forward(g, support, letter=None):
    rows = defaultdict(list)
    for i in support:
        for j, a in g[i]:
            if letter is None or a == letter:
                rows[a].append(j)
    for row in rows.values():
        check(len(set(row)) == len(row), "ambiguous support")
    return [tuple(sorted(v)) for v in rows.values()]


def extend(g, matrix, letter):
    out = {}
    for u, row in matrix.items():
        nxt = forward(g, row, letter)
        if nxt:
            out[u] = nxt[0]
    return out


def anchor(g, header):
    tag, t, bridge, *path = header.split()
    t, bridge, path = int(t), int(bridge), list(map(int, path))
    check(tag == "H" and t > 0 and bridge in (0, 1), "invalid anchor")
    check(path[0] == path[-1] == 0 and len(path) > 2 and 0 not in path[1:-1],
          "not a first return")
    labels = [dict(g[i])[j] for i, j in zip(path, path[1:])]
    z = dict(g[0])[0]
    m = {i: (i,) for i in range(len(g))}
    for _ in range(t):
        m = extend(g, m, z)
    check(m == extend(g, m, z), "padding not stationary")
    l, r = m[0], tuple(sorted(i for i, row in m.items() if 0 in row))
    if bridge:
        for a in labels+[z]*t:
            m = extend(g, m, a)
    check(m == {i: l for i in r}, "not an outer product")
    # Normalization discards the paths beginning with h root loops.
    # The excursion witness starts with another edge. Thus it survives.
    check(0 in l and 0 in r, "root missing")
    size = len(labels)+2*t if bridge else t
    return l, r, dict(padding=t, bridge=bool(bridge), anchor_length=size, excursion=path)


def closure(g, rows, start):
    """Verify closure, shortest distances and the entry of all long words."""
    check(rows and rows[0] == start and len(set(rows)) == len(rows), "missing source")
    index = {row: i for i, row in enumerate(rows)}
    depth = {start: 0}
    depth_list = []
    for i, support in enumerate(rows):
        check(support in depth and all(0 <= s < len(g) for s in support), "unreachable support")
        depth_list.append(depth[support])
        for nxt in forward(g, support):
            check(nxt in index, "missing support")
            depth.setdefault(nxt, depth[support]+1)
            check(depth[nxt] <= depth[support]+1, "incorrect distance")
    check(depth_list == sorted(depth_list), "bad breadth-first certificate")
    outside = {(0,)}-index.keys()
    for steps in range(4):
        if not outside:
            return steps, max(depth_list)
        outside = {v for s in outside for v in forward(g, s) if v not in index}
    raise ValueError("transient collection did not vanish")


def eliminate(n, left, right, pivots):
    """Apply the proposed row operations over Z, including a zero remainder test."""
    columns = [set() for _ in right]
    by_vertex = [[] for _ in range(n)]
    for j, support in enumerate(right):
        for v in support:
            by_vertex[v].append(j)
    matrix = []
    for i, support in enumerate(left):
        row = {}
        for v in support:
            for j in by_vertex[v]:
                check(j not in row, "multiple accepting walks")
                row[j] = 1
                columns[j].add(i)
        matrix.append(row)
    nnz = sum(map(len, matrix))
    peak = 1
    for i, j in pivots:
        check(0 <= i < len(left) and 0 <= j < len(right), "index")
        a = matrix[i]
        check(abs(a.get(j, 0)) == 1, "nonunit pivot")
        for h in a:
            columns[h].remove(i)
        matrix[i] = {}
        for k in list(columns[j]):
            row = matrix[k]
            c = row[j]*a[j]
            for h, value in a.items():
                z = row.get(h, 0)-c*value
                if z:
                    peak = max(peak, abs(z))
                    row[h] = z
                    columns[h].add(k)
                else:
                    del row[h]
                    columns[h].remove(k)
    check(not any(matrix) and not any(columns), "incomplete elimination")
    return dict(rank=len(pivots), nonzero=nnz, max_abs=peak)


def review(g, reverse, proof, h):
    header, *lines = proof.splitlines()
    l, r, record = anchor(g, header)
    data = {"L": [], "R": [], "P": []}
    for line in lines:
        tag, *fields = line.split()
        data[tag].append(tuple(map(int, fields)))
    a, lmax = closure(g, data["L"], l)
    d, rmax = closure(reverse, data["R"], r)
    result = eliminate(len(g), data["L"], data["R"], data["P"])
    t = record["padding"]
    return dict(**record, **result, left_supports=len(data["L"]), right_supports=len(data["R"]),
                left_transient=a, right_transient=d, left_radius=lmax, right_radius=rmax,
                outer=max(a, t+lmax), inner=max(d, t+rmax),
                middle=lmax+rmax+record["anchor_length"],
                normalized_outer=max(h+a, len(record["excursion"])-1+record["anchor_length"]+lmax),
                proof_sha256=sha256(proof.encode()).hexdigest())


def run(bin_dir=None, *, raw=None):
    source = verify_paired_orbits.REPORT
    info = json.loads(source.read_text())
    for name, expected in info["hashes"].items():
        check(sha256((ROOT/name).read_bytes()).hexdigest() == expected, "obsolete graph source")
    rows = []
    with executable("orbit_tensor", bin_dir=bin_dir) as tensor, \
            executable("paired_orbits", bin_dir=bin_dir, gmp=True) as graph:
        for row in info["rows"]:
            b, length = row["base"], row["strip_period"]
            if raw is None:
                job = paired_orbit.query(b, length)
                text = subprocess.check_output([graph], input=f"G {job}\n", text=True)
            else:
                text = (raw/f"orbit-{b}-{length}").read_text()
            g, reverse, payload = literal_graph(text, row)
            proof = subprocess.check_output([tensor], input=payload, text=True)
            summary = review(g, reverse, proof, row["core_growth"])
            print(b, length, len(g), summary["rank"], summary["middle"], flush=True)
            rows.append(dict(base=b, strip_period=length, states=len(g), **summary))
    files = [source, Path(__file__), ROOT/"scripts/orbit_tensor.cpp"]
    return dict(hashes={str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                        for p in files}, rows=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--raw", type=Path, help="reuse digest-checked orbit graph dumps")
    args = parser.parse_args()
    data = json.dumps(run(args.bin_dir, raw=args.raw), indent=2)+"\n"
    if args.write:
        REPORT.write_text(data)
    check(REPORT.read_text() == data, "tensor report mismatch")
