#!/usr/bin/env python3
"""Verify affine center invariants on entire arithmetic progressions of bases."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts.verify_temporal_center import cyclic_edges, verify as check_temporal  # noqa: E402

REPORT = ROOT/"results/alternating_groups.json"
BITS = tuple(product((0, 1), repeat=7))
SMALL = (3, 5)
# Each pair (B, S) denotes every B+Sk for integer k>=0. S=0 denotes a singleton.
FAMILIES = ([(4, 0), (8, 4), (7, 8), (13, 8), (11, 16)]
            + [(b, 32) for b in (17, 19, 25)]
            + [(33, 0), (161, 128)]
            + [(b, 128) for b in (35, 41, 65, 67, 73, 97, 99, 105)]
            + [(129, 256), (257, 0), (513, 0), (769, 0), (1025, 256)]
            + [(2**m+3, 2**(m+1)) for m in range(7, 15)]
            + [(32771, 0), (65539, 131072)]
            + [(32768*j+3, 524288) for j in range(3, 18) if j % 4 != 2]
            + [(137+256*j, 0) for j in range(8)]
            + [(2185+256*j, 4096) for j in range(16) if j % 4 != 2]
            + [(2185+256*j, 8192) for j in range(2, 32, 4)]
            + [(b, 0) for b in (14, 46, 78, 110, 142)] + [(174, 32)])


def check(ok, why):
    if not ok:
        raise ValueError(why)


def covered(b):
    if b < 3:
        return False
    if b % 2 == 0:
        return b % 4 == 0 or b % 32 == 14
    return b % 256 != 9


def coverage():
    """A finite prefix and a whole common period past all starting points."""
    modulus = 524288
    bound = max(b for b, _ in FAMILIES)+1
    check(all(b >= 4 and (s == 0 or s > 0 and modulus % s == 0)
              for b, s in FAMILIES), "family domain")
    counts = bytearray(bound+modulus)
    for u, s in FAMILIES+[(b, 0) for b in SMALL]:
        for b in range(u, len(counts), s or len(counts)):
            counts[b] += 1
    for b in range(2, len(counts)):
        check(counts[b] == int(covered(b)), ("coverage", b))
    return dict(verification_modulus=modulus, prefix_through=bound-1, modulus=256,
                excluded_classes=sum(covered(b) for b in range(3, 259)),
                excluded_odd_classes=sum(covered(b) and b % 2 for b in range(3, 259)))


def feasible(first, second, r=0, t=0, modulus=1):
    """Some k>=0 with all affine slacks nonnegative and r+(t-r)k zero mod modulus."""
    low, high = 0, None
    for a, b in zip(first, second, strict=True):
        slope = b-a
        if slope == 0:
            if a < 0:
                return False
        elif slope > 0:
            low = max(low, -(a//slope))
        else:
            upper = (-a)//slope
            high = upper if high is None else min(high, upper)
    if high is not None and low > high:
        return False
    return any((high is None or k <= high) and (r+(t-r)*k) % modulus == 0
               for k in range(low, low+modulus))


def l_slacks(b, a, q):
    return q, 2*b-2-q, q+b*a+1, b-1-q-b*a


def bounds(b, label):
    a, d, i, f, u, v, j, w, q = label
    check(a in (-1, 0) and i in (-1, 0) and j in (-1, 0)
          and f in (0, 1) and v in (0, 1) and w in (0, 1), "non-bit coefficient")
    check(q+d in (0, b), "L residue")
    return (d+b-1, 1-d, u+1, b-1-u, *l_slacks(b, a, q))


def cap(b, label, end):
    """An empty even gap is followed at H by one digit s and at O by z."""
    a, d, i, f, u, v, j, w, q = label
    s = u+v
    z = 2*s+b*j+w
    return (q+b*a+d, -q-b*a-d, i+f, -i-f, s, b-1-s, z, b-1-z, 2*z-end, end-2*z), q


def branch(b, label, end, bits):
    """Propagate forward with the first low digit free. Use four times each value."""
    a, d, i, f, u, v, j, w, q = label
    h0, h1, c1, h2, c2, h3, c3 = bits
    high0 = q+b*a+h0
    jump1 = b*(i-c1)+f+h1
    jump2 = u+h2+v-b*c2
    jump3 = b*(j-c3)+w+h3
    # Final sum = 4*(high0 + low0) + 2*(jump1 + jump2) + jump3.
    x = end-4*high0-2*(jump1+jump2)-jump3
    q1 = 4*high0+x
    q2 = 2*q1+4*jump1
    q3 = q2+4*jump2
    high1 = q1+4*(b*i+h1)
    high2 = 4*(u+h2)
    high3 = q3+4*(b*j+h3)
    high_offset = q2-4*b*h2
    digits = (x, 4*high0, high1, q2-high1, high2, q3-high2, high3, 4*end-high3)
    slacks = (*digits, *(4*b-4-z for z in digits), high_offset+4, 4*b-4-high_offset)
    inner = (-h0, (q+d)//b-x//4, -h1, c1, high_offset//4, c2, -h3, c3)
    return slacks, x, inner


def family_graph(base, step, template, offset, stride):
    """Represent each affine label by its values at k=0 and k=1 on this subprogression."""
    B = base+step*offset
    E = B+step*stride
    labels = []
    for start, delta in template["labels"]:
        check(len(start) == len(delta) == 9 and all(type(z) is int for z in start+delta),
              "malformed affine label")
        check(not any(delta[k] for k in (0, 2, 3, 5, 6, 7)), "bit depending on base")
        x = tuple(v+offset*d for v, d in zip(start, delta))
        y = tuple(v+stride*d for v, d in zip(x, delta))
        check((x[1]+x[8])//B == (y[1]+y[8])//E, "variable L quotient")
        check(all(0 <= a <= b for a, b in zip(bounds(B, x), bounds(E, y))), "label domain")
        labels.append((x, y))
    check(len(set(labels)) == len(labels), "duplicate labels")
    graph = set()
    for i, j in template["arcs"]:
        check(type(i) is type(j) is int and 0 <= i < len(labels) and 0 <= j < len(labels), "arc index")
        graph.add((labels[i], labels[j]))
    check(len(graph) == len(template["arcs"]), "duplicate arcs")
    root = tuple((0, 1, -1, 0, b-1, 1, -1, 0, b-1) for b in (B, E))
    check((root, root) in graph, "no initial self-loop")
    return B, E, graph


def recurrent(edges):
    labels = sorted({v for pair in edges for v in pair})
    ids = {v: i for i, v in enumerate(labels)}
    graph = [[] for _ in labels]
    for v, w in edges:
        graph[ids[v]].append(ids[w])
    return {(labels[i], labels[j]) for i, j in cyclic_edges(graph)}


def verify_graph(B, E, graph):
    """The three checks are root coverage, no terminal cycle and closed child expansion."""
    def terminal(x, target):
        a, r = cap(B, x[0], target[0])
        z, t = cap(E, x[1], target[1])
        return feasible(a, z, r, t, 2)

    def demand(label):
        return label[0][-1], label[1][-1]

    @cache
    def viable(x, target):
        if terminal(x, target):
            return True
        for bits in BITS:
            a, r, _ = branch(B, x[0], target[0], bits)
            z, t, _ = branch(E, x[1], target[1], bits)
            if feasible(a, z, r, t, 4):
                return True
        return False

    @cache
    def children(x, target):
        result = set()
        for bits in BITS:
            a, r, u = branch(B, x[0], target[0], bits)
            z, t, v = branch(E, x[1], target[1], bits)
            check((t-r) % 4 == 0, "unsplit child residue")
            if r % 4:
                continue
            for carry in (0, 1):
                q, s = B*carry-u[1], E*carry-v[1]
                if feasible(a+l_slacks(B, u[0], q), z+l_slacks(E, v[0], s)):
                    result.add((u+(q,), v+(s,)))
        return result

    caps = {(x, y) for x, y in graph if terminal(x, demand(y))}
    check(not recurrent(caps), "terminal cycle")
    next_labels = {}
    for x, y in graph:
        next_labels.setdefault(x, set()).update(children(x, demand(y)))
    raw = {(u, v) for x, y in graph for u in children(x, demand(y))
           for v in next_labels.get(y, ()) if viable(u, demand(v))}
    essential = recurrent(raw)
    check(essential <= graph, ("missing cyclic children", B, E, len(essential-graph)))
    stats = dict(start=B, stride=E-B, cap_arcs=len(caps), raw_arcs=len(raw),
                 cyclic_arcs=len(essential), child_queries=children.cache_info().currsize,
                 viability_queries=viable.cache_info().currsize)
    children.cache_clear()
    viable.cache_clear()
    return stats


def verify(base, step, template):
    check(len(template["labels"]) > 0, "empty candidate")
    den = gcd(4, step, *(v for _, delta in template["labels"] for v in delta))
    stride = 4//den
    return [verify_graph(*family_graph(base, step, template, i, stride)) for i in range(stride)]


def proposals(binary):
    def sample(b):
        # The lexicographic order of arcs can change near the first base.
        later = b >= 515 and ((b-3).bit_count() == 1 or b % 65536 == 32771)
        return 4 if b % 256 == 137 or later else 0

    bases = sorted({b+(t+sample(b))*s for b, s in FAMILIES for t in (0, 1)})
    raw = subprocess.check_output([binary], text=True, input="".join(f"{b}\n" for b in bases))
    lines = iter(raw.splitlines())
    graphs = {}
    for b in bases:
        tag, radix, depth, count = next(lines).split()
        check(tag == "G" and int(radix) == b and int(depth) >= 0 and int(count) > 0, f"no graph {b}")
        arcs = []
        for _ in range(int(count)):
            row = tuple(map(int, next(lines).split()))
            check(len(row) == 16, "arc size")
            edge = []
            for l in (row[:8], row[8:]):
                q = b-1 if l[1] in (1, 1-b) else -b*l[0]-l[1]
                edge.append(l+(q,))
            arcs.append(tuple(edge))
        graphs[b] = arcs
    check(next(lines, None) is None, "trailing data")
    templates = []
    for b, s in FAMILIES:
        labels, arcs = {}, []
        pos = sample(b)
        for x, y in zip(graphs[b+pos*s], graphs[b+(pos+1)*s], strict=True):
            edge = []
            for a, c in zip(x, y):
                delta = tuple(v-u for u, v in zip(a, c))
                label = tuple(v-pos*d for v, d in zip(a, delta)), delta
                edge.append(labels.setdefault(label, len(labels)))
            arcs.append(edge)
        templates.append(dict(labels=[[list(x), list(y)] for x, y in labels], arcs=arcs))
        family_graph(b, s, templates[-1], 0, 4)
    return templates


def verify_one(case):
    (b, s), template = case
    return verify(b, s, template)


def run(templates, small, workers):
    counts = coverage()
    jobs = list(zip(FAMILIES, templates, strict=True))
    # Run larger graphs first, but store all results in progression order.
    order = sorted(range(len(jobs)), key=lambda i: -len(templates[i]["arcs"]))
    if workers == 1:
        results = [verify_one(jobs[i]) for i in order]
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(verify_one, (jobs[i] for i in order)))
    checked = dict(zip(order, results, strict=True))
    rows = []
    for i, ((b, s), template) in enumerate(jobs):
        rows.append(dict(base=b, step=s, template=template, checks=checked[i]))
    explicit = []
    for b, graph in zip(SMALL, small, strict=True):
        stats = check_temporal((b, "0101", "0101", 0), graph)
        explicit.append(dict(base=b, graph=graph, checks=stats))
    return dict(coverage=counts, rows=rows, small=explicit,
                sources={p.name: sha256(p.read_bytes()).hexdigest()
                for p in (Path(__file__), ROOT/"scripts/alternating_groups.cpp",
                          ROOT/"scripts/temporal_center.cpp", ROOT/"scripts/paired_graph.hpp",
                          ROOT/"scripts/verify_temporal_center.py")})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--workers", type=int, default=4)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--saved", action="store_true", help="verify archived templates without C++")
    options.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("positive worker count required")
    if args.saved:
        saved = json.loads(REPORT.read_bytes())
        templates = [r["template"] for r in saved["rows"]]
        small = [r["graph"] for r in saved["small"]]
    else:
        with executable("alternating_groups", bin_dir=args.bin_dir) as binary:
            templates = proposals(binary)
        with executable("temporal_center", bin_dir=args.bin_dir) as binary:
            small = [subprocess.check_output([binary], input=f"{b} 0101 0101 0\n", text=True)
                     for b in SMALL]
    result = run(templates, small, args.workers)
    text = json.dumps(result, sort_keys=True, separators=(",", ":"))+"\n"
    if args.write:
        REPORT.write_text(text)
    check(text == REPORT.read_text(), "saved report differs")
    print("Checked", len(result["rows"]), "templates", result["coverage"])
