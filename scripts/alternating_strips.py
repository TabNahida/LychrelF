"""Arbitrary alternating overflows with any number of growing blocks in bases 5 and 7."""
from __future__ import annotations

import argparse
from functools import cache
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.verify_temporal_center import (  # noqa: E402
    STRIPS, REPORT as CENTER, cyclic_edges, exterior, strip_roots,
)

REPORT = ROOT / "results/alternating_strips.json"


@cache
def choices(b, kind, cut):
    """Read O then H or L using actual carries, without a table of paired moves."""
    if kind in ("o", "h", "l"):
        return tuple(single(b, kind, cut))
    if kind == "H":
        return tuple(exterior(b, cut))
    check(kind == "L" and cut is not None, "mode")
    a, d, z, c = cut
    out = []
    for q in range(2*b-1):
        D, x = divmod(q+d, b)
        for h in range(2):
            y = q+b*a+h
            if not 0 <= y < b:
                continue
            s = x+y
            j, r = divmod(s+c, b)
            if r:
                continue
            for Z in (-1, 0):
                Y = s+b*z-Z
                if not 0 <= Y < b:
                    continue
                for X in range(b):
                    if 1-b <= j-X <= 1:
                        out.append((q, X+Y, (-h, D, Z, j-X), (y, x, Y, X)))
    return tuple(out)


def single(b, kind, cut):
    """One time step. A low shift defers the output digit to the next cut."""
    _, _, a, d = cut
    for q in range(2*b-1):
        D, x = divmod(q+d, b)
        for h in (0, 1):
            y = a+h if kind == "h" else q+b*a+h
            A = q-b*h if kind == "h" else -h
            if not 0 <= y < b or not -1 <= A < b:
                continue
            if kind == "l":
                if not x:
                    for z in range(b):
                        if 1-b <= D-z <= 1:
                            yield q, y+z, (0, 0, A, D-z), (0, 0, y, z)
            else:
                yield q, y+x, (0, 0, A, D), (0, 0, y, x)


def window(b, edges, depth):
    """Extend one column at a time. Discard only edges that lie on no closed walk."""
    data = [(x, y, mode, s, i, None) for i, (x, y, mode, s) in enumerate(edges)]
    for _ in range(depth):
        ids, groups = {}, {}
        for x, y, mode, state, i, tag in data:
            for q, t, nxt, digits in choices(b, mode, state):
                src = ids.setdefault((x, q), len(ids))
                dst = ids.setdefault((y, t), len(ids))
                label = tag or (i, q, t, *nxt, *digits)
                groups.setdefault((src, dst), []).append((mode, nxt, i, label))
        graph = [[] for _ in ids]
        for x, y in groups:
            graph[x].append(y)
        data = [(x, y, *row) for x, y in cyclic_edges(graph) for row in groups[x, y]]
        stats = (len(ids), sum(map(len, groups.values())), len(data))
        yield stats, sorted({row[-1] for row in data})


def compare(binary, b, edges, depth):
    first = any(s is None for x, y, m, s in edges)
    check(not first or len(edges) == 1, "outermost")
    lines = [f"{b} {depth} {len(edges)} {int(first)}"]
    for x, y, m, s in edges:
        lines.append(" ".join(map(str, (x, y, m, *(s or (0, 0, 0, 0))))))
    text = subprocess.check_output([binary], text=True, input="\n".join(lines)+"\n")
    data = iter(text.splitlines())
    trace = []
    for stats, labels in window(b, edges, depth):
        counts = tuple(map(int, next(data).split()))
        check(counts == (*stats, len(labels)), "window counts")
        check([tuple(map(int, next(data).split())) for _ in labels] == labels,
              "first-layer projections")
        trace.append(counts)
    check(next(data, None) is None, "extra output")
    return trace, labels


def outside(binary, b):
    """Force homogeneity in time even if the number of two-step groups is unknown."""
    states, graph, log = [None], [], []
    for state in states:
        depth = 6 if b == 5 and state in ((-1, 1, 3, 0), (0, 0, 0, 1)) else 1
        trace, rows = compare(binary, b, [(0, 0, "H", state)], depth)
        check(all(q == t for _, q, t, *_ in rows) and len({r[1] for r in rows}) == len(rows),
              "temporal ambiguity")
        links = []
        for row in rows:
            target = row[3:7]
            if target not in states:
                states.append(target)
            links.append(states.index(target))
        graph.append(links)
        log.append(dict(cut=state, windows=trace,
                        sums_and_destinations=[(r[1], j) for r, j in zip(rows, links)]))
    ring = STRIPS[b]
    check({(states[i], states[j]) for i, j in cyclic_edges(graph)}
          == set(zip(ring, ring[1:]+ring[:1])), "unexpected radial cycle")
    return log


def seams(b):
    """Permit a shift to the next radial offset. Never shift in adjacent groups."""
    n = len(STRIPS[b])
    roots, digits = strip_roots(b)

    def cut(i, mode):
        s = STRIPS[b][i]
        return s if mode == "H" else (*s[:2], *roots[i][1][0])

    edges, expected = [], []
    for i in range(n):
        for prev, mode in ((0, "H"), (1, "H"), (0, "L")):
            j = (i+int(mode == "L")) % n
            edges.append((2*i+prev, 2*j+int(mode == "L"), mode, cut(i, mode)))
            pair = digits[i][:2]+digits[j][2:]
            expected.append((len(edges)-1, sum(digits[i][2:]), sum(digits[j][2:]),
                             *cut((i+1) % n, mode), *pair))
    return edges, expected


def certify(binary, b, center):
    exterior_log = outside(binary, b)
    edges, expected = seams(b)
    trace, tags = compare(binary, b, edges, 7 if b == 5 else 2)
    check(tags == expected, "unforced seam")
    _, digits = strip_roots(b)
    streams = ["".join(str(row[i]) for row in digits) for i in range(4)]
    n = len(digits)
    check(all((s+s).find(s, 1) == n for s in streams), "nonprimitive ring")
    for h, l in zip(streams[::2], streams[1::2]):
        check(h[::-1] not in l+l, "possible middle block")
    row, = [r for r in center["cases"] if r["base"] == b and "exterior_cycle" in r]
    check(row["exterior_cycle"] == list(map(list, STRIPS[b])) and
          row["output_digits"] == list(map(list, digits)), "center uses different ring")
    return dict(base=b, exterior=exterior_log, ring=STRIPS[b], outward_to_inward=streams,
                seam_windows=trace, center_digest=row["graph_sha256"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    center = json.loads(CENTER.read_text())
    with executable("alternating_strips", bin_dir=args.bin_dir) as exe:
        rows = [certify(exe, b, center) for b in (5, 7)]
    store(REPORT, {"scope": "Strict alternation, arbitrary growing words and period",
                   "window_counts": ["vertices", "edges", "cyclic_edges", "first_labels"],
                   "cases": rows}, args.write)
    print("Verified alternating exterior and seam windows in bases 5 and 7")


if __name__ == "__main__":
    main()
