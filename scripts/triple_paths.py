"""Check the base-197 exterior paths that end on a nonconstant triple.

The stored graph is an existence certificate. Verifying the graph needs
only Python. --search also exhausts the exterior from the root using two
C++ column solvers and compares the whole trimmed graph.
"""
from __future__ import annotations

import argparse
import json
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import verify_base197_one_run as single  # noqa: E402
from scripts.paired_seeds import pair  # noqa: E402
from scripts.triple197 import B, ct, read, step  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

GRAPH = ROOT / "results/triple197_graph.txt"
REPORT = ROOT / "results/triple197_paths.json"
PATTERN = "OHOHOH"
NUM = {259: 1, 302: 1, 379: 1, 402: -1}
FACTOR = {0: 1, 107: -1, 128: -1, 143: -1, 150: -1, 250: 1, 271: 1, 355: -1}
DEN = {i: FACTOR.get(i, 0) - FACTOR.get(i-100, 0)
       for i in sorted(set(FACTOR) | {j+100 for j in FACTOR})}


def parse(text):
    lines = iter(text.splitlines())
    tag, *header = next(lines).split()
    check(tag == "G", "graph header")
    nodes, arcs, useful, targets = map(int, header)
    terms, cuts, graph = {}, {}, defaultdict(list)
    for line in lines:
        tag, *fields = line.split()
        v, *args = map(int, fields)
        if tag == "T":
            check(v not in terms and len(args) == 3, "terminal label")
            terms[v] = tuple(args)
        elif tag == "V":
            check(v not in cuts and len(args) == 12, "cut")
            cuts[v] = tuple(zip(args[::2], args[1::2]))
        elif tag == "E":
            check(len(args) == 3, "edge")
            graph[v].append(tuple(args))
        else:
            raise ValueError("unknown record")
    check(len(terms) == targets == 18 and terms.keys() <= cuts.keys(), "target set")
    check(len(cuts) == useful == len(set(cuts.values())) and cuts.keys() == graph.keys(),
          "cut counts")
    check(cuts[0] == ((0, 0),)*6 and len(graph[0]) == 1, "root")
    return (nodes, arcs), cuts, graph, terms


def interior(total, middle, axis):
    """Reconstruct the low-to-high digits from the previous circuit."""
    check(0 <= axis < 3 and 0 <= middle < B and 0 <= total-middle <= 2*(B-1),
          "triple range")
    u = [0]*3
    u[axis] = middle
    u[(axis+1)%3] = min(total-middle, B-1)
    u[(axis+2)%3] = total-sum(u)
    j = axis
    for i in range(6):
        sums = [u[h]+u[(2*j-h)%3] for h in range(3)]
        carry = 0
        for a in sums:
            carry = (carry+a)//B
        for h, a in enumerate(sums):
            carry, u[h] = divmod(a+carry, B)
        if i%2:
            j = (j+2)%3
    check((sum(u), u[j], j) == (total, middle, axis) and len(set(u)) > 1, "axis return")
    return tuple(u)


def close(cut, terminal):
    """Evaluate a padded middle at two consecutive lengths at each step."""
    u = interior(*terminal)
    r = (2*terminal[2]+1)%3

    def word(width):
        return tuple(u[i%3] for i in reversed(range(width)))

    small, big = word(r), word(r+3)
    for i, (a, d) in enumerate(cut):
        def add(z):
            val = ct.number(B, z) + ct.number(B, z[::-1]) + a*B**len(z) + d
            digits = []
            for _ in range(len(z)+i%2):
                val, x = divmod(val, B)
                digits.append(x)
            check(val == 0, "gap width")
            return tuple(reversed(digits))

        small, big = add(small), add(big)
        check(big[3:] == small and len(set(big[:3])) > 1, "gap insertion")
    check(small == word(r+3) and big == word(r+6), "gap periodicity")


def verify_graph(cuts, graph, terms):
    lookup = {state: i for i, state in cuts.items()}
    rot = {i: lookup[s[2:]+s[:2]] for i, s in cuts.items()}
    reachable, queue = {0}, [0]
    for v in queue:
        labels = set()
        for t, x, y in graph[v]:
            check(t and (x, y) not in labels and
                  pair(B, PATTERN, cuts[v], cuts[t]) == (x, y), "edge or ambiguous digits")
            if v == 0:
                for i in range(6):
                    check(pair(B, PATTERN[i:]+PATTERN[:i], cuts[0],
                               cuts[t][i:]+cuts[t][:i]) ==
                          ((196, 195) if i%2 else (1, 194)), "root digits")
            labels.add((x, y))
            if t not in reachable:
                queue.append(t)
                reachable.add(t)
        check(sorted(rot[t] for t, *_ in graph[v]) == sorted(t for t, *_ in graph[rot[v]]),
              "time rotation")
        if v in terms:
            close(cuts[v], terms[v])
            check(terms[rot[v]][2] == (terms[v][2]+2)%3, "axis rotation")
    check(reachable == cuts.keys(), "unreachable cut")


def numerator(graph, terms):
    """Multiply the first-arrival series at every vertex by the guessed denominator.

    After its degree there is no source term. One identically zero layer
    then proves that all later coefficients vanish.
    """
    parents = defaultdict(list)
    for i, row in graph.items():
        if i not in terms:
            for v, *_ in row:
                parents[v].append(i)
    vector, root = {}, {}
    for k in range(1+len(graph)+max(DEN)):
        nxt = defaultdict(int)
        for v, a in vector.items():
            for u in parents[v]:
                nxt[u] += a
        if k in DEN:
            nxt.update(dict.fromkeys(terms, DEN[k]))
        vector = {v: a for v, a in nxt.items() if a}
        if 0 in vector:
            root[k] = vector[0]
        if k >= max(DEN) and not vector:
            check(root == {i: 3*a for i, a in NUM.items()}, "first-passage series")
            return k
    raise ValueError("polynomial identity not proved")


def orbits(n, coefficients=NUM):
    """Count the paths of width at most n/2 with compatible gap length."""
    seq = []
    for w in range(n//2+1):
        seq.append(coefficients.get(w, 0)-sum(v*seq[w-i] for i, v in DEN.items() if 0 < i <= w))
    return sum(seq)


def from_path(graph, terms, target):
    queue, parent = [0], {0: None}
    for v in queue:
        if v in terms:
            if terms[v] == target:
                break
            continue
        for j, y, x in graph[v]:
            if j not in parent:
                parent[j] = v, y, x
                queue.append(j)
    else:
        raise ValueError("missing path")
    left, right = [], []
    while v:
        v, y, x = parent[v]
        left.append(y)
        right.append(x)
    check(target[2] == 1, "expected an empty gap")
    word = tuple(left[::-1]+right)
    # Move forward three steps. Removing one complete triple here gives
    # the previous round in this phase, checked independently in triple197.
    z = word
    for _ in range(3):
        z = step(B, z)
    seed = z[:len(left)-3]+z[len(left):]
    u = seed
    for _ in range(3):
        u = step(B, u)
    check(u == word, "three-step entrance")
    return seed


def verify(text):
    (nodes, arcs), cuts, graph, terms = parse(text)
    verify_graph(cuts, graph, terms)
    layer = numerator(graph, terms)
    seeds = [from_path(graph, terms, t) for t in ((336, 156, 1), (252, 40, 1))]
    check(seeds == read(), "digit lines")
    base = json.loads((ROOT / "results/base197_one_run.json").read_bytes())
    one_graph, ends = single.expand(base)
    single.check_columns(one_graph, ends)
    single.verify_series(base["counting_graph"])
    one = {189: 3, 198: 3, 232: 3, 326: -3, 332: -3, 437: 3}
    combined = {**one, **NUM}
    lengths = (518, 604, 718, 1000, 3000, 10000)
    return dict(graph_sha256=sha256(text.encode()).hexdigest(), base=B, pattern=PATTERN,
                exterior_vertices=nodes, exterior_edges=arcs, live_vertices=len(cuts),
                live_edges=sum(map(len, graph.values())), accepting_vertices=len(terms),
                zero_layer=layer, numerator_per_residue=NUM, denominator=DEN,
                orbits_by_length={i: orbits(i) for i in lengths},
                including_single_runs={i: orbits(i, combined) for i in lengths})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    args = ap.parse_args()
    if args.search:
        raw = subprocess.check_output([args.bin_dir / "triple197"], text=True)
    else:
        raw = GRAPH.read_text()
    record = verify(raw)
    if args.search and args.write:
        GRAPH.write_text(raw)
    else:
        check(raw == GRAPH.read_text(), "trimmed graph")
    store(REPORT, record, args.write)
    print("Verified", record["live_edges"], "edges and the generating function")


if __name__ == "__main__":
    main()
