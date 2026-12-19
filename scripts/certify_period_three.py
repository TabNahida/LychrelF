#!/usr/bin/env python3
"""All-width base census and complete useful period-three graphs."""
import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.one_run_cuts import bulk_cut, one_run_base_bound

SUMS = ROOT / "scripts/period_three_sums.cpp"
DIGITS = ROOT / "scripts/period_three_digits.cpp"
CENSUS = ROOT / "results/period_three_census.json"
GRAMMARS = ROOT / "results/period_three_languages.json"
MAX_BASE = one_run_base_bound(3, 1, 10)
LIMIT = (MAX_BASE-1)//49
CHUNK = 25000


def check(ok, message):
    if not ok:
        raise ValueError(message)


def chunks():
    for start in range(1, LIMIT+1, CHUNK):
        yield start, min(start+CHUNK-1, LIMIT)


def execute(directory, threads):
    def run(job):
        name, first, last = job
        with (directory/f"{name}{first}").open("wb") as out:
            subprocess.run([directory/name, str(first), str(last)], stdout=out, check=True)

    for name, code in (("s", SUMS), ("d", DIGITS)):
        subprocess.run(["g++", "-std=c++20", "-Wall", "-Wextra", "-O3", "-march=native",
                        code, "-o", directory/name], check=True)
    jobs = [(name, first, last) for first, last in chunks() for name in ("s", "d")]
    with ThreadPoolExecutor(max_workers=threads) as pool:
        list(pool.map(run, jobs))


def compare(directory):
    blocks, hits = [], []
    total = [0]*4
    for first, last in chunks():
        sums, digits = [(directory/f"{name}{first}").read_bytes() for name in ("s", "d")]
        counts = [0]*4
        for k, a, b in zip(range(first, last+1), sums.splitlines(), digits.splitlines(),
                           strict=True):
            key, vertices, arcs, distances = a.split(b" ", 3)
            other, raw, edges2, independent = b.split(b" ", 3)
            if key != other or int(key) != 49*k+1 or distances != independent:
                raise ValueError(("census mismatch", k))
            n, edges, m, raw_edges = int(vertices), int(arcs), int(raw), int(edges2)
            if not (0 < n <= m and n-1 <= edges and m-1 <= raw_edges):
                raise ValueError(("counts", k))
            counts[0] += n
            counts[1] += edges
            counts[2] += m
            counts[3] += raw_edges
            if distances != b"0 0 0 0 0 0":
                base = int(key)
                widths = list(map(int, distances.split()))
                check(len(widths) == 6, "width vector")
                hits.append(dict(base=base, vertices=n, edges=edges, raw_vertices=m,
                                 raw_edges=raw_edges, distances=widths))
        blocks.append(dict(first=first, last=last, totals=counts,
                           sums_sha256=sha256(sums).hexdigest(),
                           digits_sha256=sha256(digits).hexdigest()))
        total = [x+y for x, y in zip(total, counts)]
    return dict(max_base=MAX_BASE, candidates=LIMIT, totals=total,
                sums_source=sha256(SUMS.read_bytes()).hexdigest(),
                digits_source=sha256(DIGITS.read_bytes()).hexdigest(),
                blocks=blocks, accepting=hits)


def moves(b, state):
    (c, h), (d, g), (e, z) = state or ((0, 0), (0, 0), (0, 0))
    for A, B, C, H, I, f in product((0, 1), repeat=6):
        if not state and not f:
            continue
        y = z+f
        if y < 0 or y >= b:
            continue
        u = c+H-b*(A+h)
        v = d+I-b*(B+g)
        w = e+y-b*C
        q, rem = divmod(-2*u-v-w, 3)
        if rem:
            continue
        r = 2*q+u
        t = 2*r+v
        X, Y, Z = t+e-b*C, q+c-b*A, r+d-b*B
        y1, y2 = q+H-b*h, r+I-b*g
        offset = t-b*f
        if (0 <= X < b and 0 <= Y < b and 0 <= Z < b and -1 <= offset < b
                and 0 <= y1 < b and 0 <= y2 < b and (state or min(y1, y2))):
            yield ((A, H), (B, I), (C, offset)), (X, Y, Z, y, y1, y2)


def language(hit):
    b = hit["base"]
    terminals = {bulk_cut(b, (0, 0, 1), j*((b-1)//7)): j for j in range(1, 7)}
    nodes = [()]
    parents = defaultdict(list)
    depth = {(): 0}
    widths = [0]*6
    for s in nodes:
        if s in terminals:
            widths[terminals[s]-1] = depth[s]
        for target, label in moves(b, s):
            if target not in depth:
                nodes.append(target)
                depth[target] = depth[s]+1
            parents[target].append((s, label))
    check(widths == hit["distances"] and len(nodes) == hit["vertices"] and
          sum(map(len, parents.values())) == hit["edges"], ("recovery", b))
    queue = [s for s in terminals if s in depth]
    live = set(queue)
    for s in queue:
        for v, _ in parents[s]:
            if v not in live:
                live.add(v)
                queue.append(v)
    ids = {s: i for i, s in enumerate(s for s in nodes if s in live)}
    arcs = sorted([ids[u], ids[v], *label] for v in ids for u, label in parents[v])
    return dict(base=b, vertices=len(live), arcs=arcs,
                ends={str(ids[s]): j*((b-1)//7) for s, j in terminals.items() if s in ids})


def save(census):
    graphs = [language(row) for row in census["accepting"]]
    CENSUS.write_text(json.dumps(census, indent=2)+"\n")
    GRAMMARS.write_text(json.dumps(graphs, separators=(",", ":"))+"\n")
    print(census["candidates"], "bases,", len(graphs), "accepting,",
          sum(row["vertices"] for row in graphs), "useful vertices")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("positive thread count required")
    with tempfile.TemporaryDirectory() as tmp:
        execute(Path(tmp), args.threads)
        save(compare(Path(tmp)))
