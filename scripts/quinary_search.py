"""Recover and count disjoint base-five orbits from the exterior and center searches."""
from __future__ import annotations

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402
from scripts import quinary as q, quinary_codes as qc, quinary_loop as loop  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.verify_temporal_center import cyclic_edges  # noqa: E402

REPORT = ROOT / "results/quinary_paths.json"
PAT = paired.modes(q.BITS)


def inverse(bits):
    return "".join(str(1-int(k)) for k in bits)


def complement(x):
    return tuple(4-d for d in x)


def opposite(cut):
    return tuple(((5 if h == "H" else 1)-2-a, 1-d)
                 for h, (a, d) in zip(PAT, cut, strict=True))


def pairs(words):
    data = iter(map(int, words))
    return tuple(zip(data, data, strict=True))


def simple_paths(graph, cycles):
    """One representative per choice of exits, removing full turns."""
    stack = [(0, [], set())]
    while stack:
        v, path, seen = stack.pop()
        if graph[v] == [v]:
            yield path
            continue
        for u in graph[v]:
            if u not in seen:
                extra = seen | {v} if v in cycles else seen
                stack.append((u, path+[u], extra))


def exterior(data):
    cuts, graph, flips, labels = [], [], {}, set()
    for line in data.splitlines():
        if line.startswith("N "):
            labels.add(line.split()[1])
        elif line.startswith("G "):
            vertices, edges, count = map(int, line.split()[1:])
        else:
            info, targets = line.split(":")
            i, *cut = info.split()
            i = int(i)
            check(i == len(graph) and len(cut) == (44 if i else 0), "cut index")
            cuts.append(pairs(cut))
            graph.append([])
            for arc in map(int, targets.split()):
                dest, flip = divmod(arc, 2)
                check((i, dest) not in flips, "parallel exterior labels")
                graph[i].append(dest)
                flips[i, dest] = flip
    check(len(graph) == count, "graph size")
    cycles = {}
    for i, j in cyclic_edges(graph):
        check(i not in cycles, "branching circuit")
        cycles[i] = j

    def recover(path):
        """Lift a walk out of the complement quotient from its actual first edge."""
        sign = prev = 0
        rows = [()]
        for v in path:
            sign ^= flips[prev, v]
            rows.append(opposite(cuts[v]) if sign else cuts[v])
            prev = v
        c = paired.carry_word(5, PAT, rows[-1])
        check(c and (c in labels or inverse(c) in labels), "terminal carries")
        return c, rows

    roots, items = {}, []
    for path in sorted(simple_paths(graph, cycles), key=lambda x: (len(x), x)):
        c, states = recover(path)
        # Use the original column formulas at every edge, including the first
        # one where all leading digits must be positive.
        word = [paired.labels(5, PAT, u, v)[0] for u, v in zip(states, states[1:])]
        high = tuple(a for a, b in word)
        low = tuple(b for a, b in word[::-1])
        j = next(i for i, v in enumerate(path) if v in cycles)
        w = len(path)
        root = path[j]
        if c in {v for p, v in q.CASES}:
            roots.setdefault(c, states)
        piece = dict(width=w, carries=c, high=show(high), low=show(low))
        if j < w-1:
            j += 1
            insert, v = [], root
            while True:
                v = cycles[v]
                insert.append(v)
                if v == root:
                    break
            check(all(i in insert for i in path[:-1] if i in cycles), "two separate loops")
            d, more = recover(path[:j]+insert+path[j:])
            check(d == inverse(c), "orientation after one turn")
            turn = [paired.labels(5, PAT, u, v)[0] for u, v in
                    zip(more[j:j+len(insert)], more[j+1:j+1+len(insert)], strict=True)]
            piece.update(after=j, lap=len(turn), left=show(a for a, b in turn),
                         right=show(b for a, b in turn[::-1]))
        items.append(piece)
    check(set(roots) == {v for p, v in q.CASES}, "missing shortest path")
    summary = dict(vertices=vertices, edges=edges, neutral=len(labels), productive=count,
                   transitions=sum(map(len, graph)), cyclic=len(cycles))
    return items, roots, summary


def centers(data, roots):
    """Recover all eight reference words with ordinary input carries in Python."""
    jobs = {(job[2], job[3]): (job, digits) for job, digits in q.inputs()}
    lines = iter(data.splitlines())
    for line in lines:
        tag, c, e, radius = line.split()
        job, old = jobs.pop((c, int(e)))
        check(tag == "C" and int(radius) == job[5] and len(roots[c]) == job[4]+1, "radii")
        tag, *fields = next(lines).split()
        stages = pairs(fields)
        check(tag == "P" and len(stages) == len(PAT)*(job[5]+1), "center path")
        path = [stages[i:i+len(PAT)] for i in range(0, len(stages), len(PAT))]
        phases = paired.example(5, q.BITS, c, int(e), path, outer=roots[c])
        check(tuple(paired.materialize(5, phases[0], 0)) == old, "different shortest witness")
    check(not jobs, "omitted center")


def show(digits):
    return "".join(map(str, digits))


def shell(item, n):
    check(n >= 0 and (not n or item.get("lap")), "invalid winding")
    high, low = tuple(map(int, item["high"])), tuple(map(int, item["low"]))
    c = item["carries"]
    if n:
        j = item["after"]
        a, z = tuple(map(int, item["left"])), tuple(map(int, item["right"]))
        turns, odd = divmod(n, 2)
        x, y = high[j:], low[:-j]
        if odd:
            x, y, c = a+complement(x), complement(y)+z, inverse(c)
        high = high[:j]+(a+complement(a))*turns+x
        low = y+(complement(z)+z)*turns+low[-j:]
    return high, low, c


def middle(item, odd, references):
    for (b, s, c, e, w, r), digits in references:
        if e == odd and item["carries"] in (c, inverse(c)):
            return digits[w:-w], c, r
    raise ValueError("unknown center")


def seed(item, odd, n, k, references):
    x, y, c = shell(item, n)
    z, original, _ = middle(item, odd, references)
    if c != original:
        z = complement(z)
    check(k >= 0, "negative growth")
    return q.paired.insert(x+z+y, len(x), 4*int(c[-1]), 5, k)


def code(item, n):
    x, y, _ = shell(item, n)
    return tuple(zip(x, reversed(y), strict=True))


def prefix_test(items):
    """Unambiguous prefix code, including every number of full laps.

    Each state has a path to a terminal. The two edges at a branch have
    different targets even when they carry the same symbol.
    """
    graph = [[]]
    terms = set()

    def append(v, word, close=False):
        check(word, "empty factor")
        root = v
        for i, pair in enumerate(word):
            u = root if close and i+1 == len(word) else len(graph)
            if u == len(graph):
                graph.append([])
            graph[v].append((pair, u))
            v = u
        return v

    for item in items:
        if "lap" not in item:
            terms.add(append(0, code(item, 0)))
            continue
        j, width = item["after"], 2*item["lap"]
        for n in (0, 1):
            x, y = code(item, n), code(item, n+2)
            check(y[:j]+y[j+width:] == x, "cycle splice")
            v = append(0, x[:j])
            append(v, y[j:j+width], True)
            terms.add(append(v, x[j:]))

    todo = [(0, 0, False)]
    seen = set(todo)
    for i, j, different in todo:
        check(not different or (i not in terms and j not in terms), "overlapping prefixes")
        for a, x in graph[i]:
            for b, y in graph[j]:
                if a == b:
                    key = min(x, y), max(x, y), different or x != y
                    if key not in seen:
                        todo.append(key)
                        seen.add(key)
    return dict(states=len(graph), pairs=len(seen), terminals=len(terms))


def count(widths, length):
    total = 0
    for width, shift in widths:
        for i in range(5):
            left = length-width-2*i
            if left >= 0:
                total += 1+(left//shift if shift else 0)
    return total


def bands(items, d):
    """One band per (exterior path, center parity, number of full turns)."""
    references = list(q.inputs())
    table = {}
    for item in items:
        for e in (0, 1):
            _, _, r = middle(item, e, references)
            width, m = 2*(item["width"]+r), 2*r+1
            if width > d:
                continue
            budget = (d-width)//2
            if m not in table or len(table[m]) <= budget:
                table[m] = qc.numbers(budget, m)
            a = table[m]
            lap = item.get("lap", 0)
            for n in range(1+budget//lap if lap else 1):
                k = budget-n*lap
                yield item, e, n, a, sum(a[max(0, k-4):k+1])


def combined(items, d):
    return sum(size for *_, size in bands(items, d))


def select(items, d, index):
    check(index >= 0, "negative index")
    for item, e, n, a, size in bands(items, d):
        if index >= size:
            index -= size
            continue
        x, _, c = shell(item, n)
        references = list(q.inputs())
        r = middle(item, e, references)[2]
        word = seed(item, e, n, 0, references)
        rows = qc.sc.rows((5, q.BITS, c, e, len(x), r), word)
        y, binary, t = qc.at_length(rows, d, a, index)
        qc.check_length(rows, y, binary, t)
        return y
    raise ValueError("index exceeds count")


def winding(traces, j, size):
    """Check both parity classes at every phase.

    Inserting two laps preserves the orientation. For each fixed value
    of k the step is then a quadratic identity in (5**size)**turns.
    """
    for residue in (0, 1):
        for (x, a), (y, b), (z, c) in zip(*traces[residue::2], strict=True):
            high, low = y[j:j+size], y[-j-size:-j]
            check(a == b == c and len(high) == len(low) == size and
                  x[:j]+high+x[j:-j]+low+x[-j:] == y and
                  x[:j]+high*2+x[j:-j]+low*2+x[-j:] == z, "two-lap polynomial")


def verify(items):
    check(len(items) == 12, "shells")
    references = list(q.inputs())
    widths = []
    for item in items:
        w = item["width"]
        check(len(item["high"]) == len(item["low"]) == w, "outer width")
        if "lap" in item:
            check(6 <= item["after"] < w and len(item["left"]) == len(item["right"]) ==
                  item["lap"], "loop positions")
        for e in (0, 1):
            core, _, radius = middle(item, e, references)
            widths.append((2*w+len(core), 2*item.get("lap", 0)))
            traces = []
            for n in range(6 if "lap" in item else 1):
                x, y, actual = shell(item, n)
                job = 5, q.BITS, actual, e, len(x), radius
                word = seed(item, e, n, 0, references)
                q.paired.certify(job, word)
                qc.sc.rows(job, word)
                traces.append(q.paired.phases(job, word))
                check(all((u[-2:] == (3, 0)) == (i == 0) and u[:6] != u[:-7:-1]
                          for i, (u, d) in enumerate(traces[-1])), "marker or mismatch")
            if "lap" in item:
                winding(traces, item["after"], 2*item["lap"])
    check(seed(items[0], 0, 2, 0, references) == loop.family(1, 0), "Lean subfamily")
    slope = sum(Fraction(5, d) for w, d in widths if d)
    coded = {str(n): combined(items, n) for n in
             (1622, 1700, 1773, 1887, 2000, 2500, 3000, 5000, 10000)}
    for d in (1700, 2000, 2500, 3000, 10000):
        total = coded[str(d)]
        check(total >= count(widths, d) and (d < 1772 or total >= qc.count(d)), "band count")
        indices = [0, total//2, total-1]
        check(len({select(items, d, i) for i in indices}) == 3, "selection")
    return dict(prefix=prefix_test(items), width_and_increment=widths,
                coded_counts=coded,
                slope=[slope.numerator, slope.denominator],
                counts={str(n): count(widths, n) for n in (1622, 1700, 2000, 3000, 5000, 10000,
                                                          100000, 1000000)})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--search", action="store_true")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--seed", nargs=4, type=int, metavar=("PATH", "ODD", "N", "K"))
    group.add_argument("--count", type=int, metavar="D")
    group.add_argument("--select", nargs=2, type=int, metavar=("D", "INDEX"))
    args = ap.parse_args()
    if args.write and not args.search:
        ap.error("--write requires --search")
    if args.search:
        binary = args.bin_dir/"quinary_search"
        outside = subprocess.check_output([binary, "outer"], text=True,
                                          input="".join(c+"\n" for w, c in q.CASES))
        items, roots, search = exterior(outside)
        inside = subprocess.check_output([binary, "centers"], text=True,
                                         input="".join(f"{c} {e}\n" for w, c in q.CASES
                                                       for e in (0, 1)))
        centers(inside, roots)
    else:
        old = json.loads(REPORT.read_text())
        items, search = old["shells"], old["search"]
    if args.count is not None or args.select:
        if args.write or args.search:
            ap.error("query the checked data separately from --search and --write")
        if args.select:
            print(show(select(items, *args.select)))
        else:
            print(combined(items, args.count))
        return
    report = verify(items)
    store(REPORT, dict(search=search, shells=items, **report), args.write)
    if args.seed:
        i, e, n, k = args.seed
        check(1 <= i <= len(items), "path number")
        print(show(seed(items[i-1], e, n, k, list(q.inputs()))))
    else:
        print("Verified", len(items), "shells and", report["coded_counts"]["3000"],
              "disjoint trajectories at 3000 digits")


if __name__ == "__main__":
    main()
