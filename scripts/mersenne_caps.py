"""Check the all-exponent upper bound on tight streaks for b = 2**L - 1.

The native generator determinizes and merges states.  Here a separate
non-deterministic construction checks inclusion only, on *all* word
lengths.  No hash, sample of bases or state count can imply inclusion.
See docs/mersenne-caps.md for the interpretation of the carries.
"""
from __future__ import annotations

import argparse
from functools import cache
from itertools import product
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts import proof_replay  # noqa: E402
from scripts.five_pairs import MODULES as BASE_MODULES, streak, verify_table, witness  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ROOT = proof_replay.ROOT
DATA = ROOT/"results/mersenne_caps.dfa"
REPORT = ROOT/"results/mersenne_caps.json"
SHORT = ROOT/"results/mersenne_short.json"
LEAN = ROOT/"results/mersenne_caps_lean.json"
MODULES = BASE_MODULES + ("CapLane", "CapTie", "CapEdge", "CapCount")
KEYS = ["MersenneRate.Cap."+k for k in (
    "digits_bound", "budget", "short", "after_growth", "outer", "inner",
    "restricted", "tie_rule", "tie_arith", "first", "suffix", "pair_eq", "lane_sum")]


def read(text):
    """D[n,k,s] = initial state, transition table, masks of allowed high bits."""
    lines = iter(text.splitlines())
    automata = {}
    for n in range(3, 10):
        for k in range(3, min(5, n)+1):
            for s in range(1, 4):
                a, b, c, count, initial = map(int, next(lines, "").split())
                check((a, b, c) == (n, k, s) and 0 <= initial < count, "header")
                arcs, final = [], []
                arity = 1 << (k-1)
                for _ in range(count):
                    bits, *row = map(int, next(lines, "").split())
                    check(0 <= bits < 1 << arity, "last bits")
                    check(len(row) == arity and all(0 <= v < count for v in row), "edge")
                    arcs.append(row)
                    final.append(bits)
                check(not final[0] and not any(arcs[0]), "dead state")
                automata[n, k, s] = initial, arcs, final
    check(next(lines, None) is None, "trailing data")
    return automata


def tiny(s):
    # For L >= 5, the low L bits of -2 encode b-1.
    candidates = {1: [0, 1, 2, 3, -2], 2: list(range(1, 8)), 3: [-2]}[s]
    states = [(), tuple(candidates)]
    arcs, final = [(0, 0)], [0]
    for rem in states:
        if not rem:
            continue
        out = []
        for bit in (0, 1):
            t = tuple(q//2 for q in rem if q % 2 == bit)
            if t not in states:
                states.append(t)
            out.append(states.index(t))
        arcs.append(out)
        final.append(int(-1 in rem or 0 in rem))
    return 1, arcs, final


# Track subsets of four possible types for the unread high part of Z.
# Type 0 = empty, 1 = all zero, 2 = all one, 3 = mixed.
ZEROES = 3
ONES = 5


def prepend(bit, tail):
    return bit+1 if tail in (0, bit+1) else 3


UPDATE = [[sum(1 << t for t in range(4) if a >> prepend(b, t) & 1)
           for b in (0, 1)] for a in range(16)]


def port(i, j, h, f, z, mark):
    return i + 2*j + 4*h + 8*f + 16*z + 32*mark


def root(s, y):
    """First pair. An edge carries (source, target, port, next vertex)."""
    d = int(s != 1) + int(y == 1)
    start, edges, end = set(), {}, {}
    for i in (0, 1):
        at = 10*i
        start.add(at)
        pivot = 5-d
        for j in range(5):
            tail = j >= pivot
            h = not tail and (y == 1 or (y == 3 and j == 0))
            tag = j-pivot+1 if tail else 0
            z = (y-1+i) >> j & 1
            edges[at+j] = [(0, 0, port(i, 1, h, 0, z, tag), at+j+1)]
        letter = port(i, 1, y == 1, 0, 0, 0)
        edges.setdefault(at+pivot, []).append((0, 0, letter, at+pivot))
        end[at+5] = i, [(0, 0)]
    return start, edges, end


@cache
def initial(d, u):
    i, j = u % 2, u//2 % 2
    out = []
    for I, J in product((0, 1), repeat=2):
        for delta in range(-3, 1 << d):
            # The low digit is obtained from Z + j-I + b*(i-J).
            out.append((I, J, delta, delta+(i << d), i+I, j-I-i+J, 0, i, 0, 15, False, False))
    return out


@cache
def extend_symbol(d, state, u):
    """Extend the old port in one bit position, from low to high."""
    I, J, delta, x, z, r, y, c, kind, allowed, seen_z, seen_r = state
    a, f, p, mark = u//4 % 2, u//8 % 2, u//16 % 2, u//32
    out = []
    for h, F in (((0, 0),) if mark else ((0, 0), (1, 0), (0, 1), (1, 1))):
        if a != F and (a != h or F != f):
            continue
        xx, xb = divmod(x+((a+F) << d), 2)
        zz, zb = divmod(z+a+h+F+f+(delta if mark == 1 else 0), 2)
        rr, rb = divmod(r+zb, 2)
        yy, yb = divmod(y+p+rb, 2)
        permit = UPDATE[allowed][zb]
        cc, k = divmod(c+a+F, 2)
        shape = kind | (1 << k)
        if h != f:
            neutral = 0
            if shape == 1 and cc == 1 and zz == 2:
                neutral = ZEROES
            if shape == 2 and cc == 0 and zz == 1:
                neutral = ONES
            permit &= neutral if a != F else 15-neutral
        if permit:
            t = (I, J, delta, xx, zz, rr, yy, cc, shape, permit, seen_z or not zb, seen_r or not rb)
            out.append((t, xb, yb, port(I, J, h, F, zb, mark)))
    return out


def end_bits(d, state, i):
    _, J, delta, x, z, r, y, _, _, allowed, seen_z, seen_r = state
    if not (allowed & 1 and seen_z and seen_r):
        return None
    if z+(delta if d == 0 else 0) or r+i-J:
        return None
    return (x, y) if x in (0, 1) and y in (0, 1) else None


def extend(graph, d, bit, src, dst):
    """Adjoin a pair and require the known suffix languages on the output."""
    starts, old, final = graph
    start_a, go_a, last_a = src
    start_b, go_b, last_b = dst
    mask = len(go_b[0])-1
    if not start_b or not starts:
        return set(), {}, {}
    nodes, links, ends, back = {}, {}, {}, {}
    labels = []

    def admit(key):
        index = nodes.get(key)
        if index is None:
            nodes[key] = index = len(labels)
            labels.append(key)
        return index

    roots = set()
    for v in starts:
        u = old[v][0][2]
        for q in initial(d, u % 4):
            roots.add(admit((v, start_a, start_b, q)))
    for node, (v, sa, sb, q) in enumerate(labels):
        if v in final:
            i, items = final[v]
            h = end_bits(d, q, i)
            if h:
                xb, yb = h
                ev = [(x+xb*bit, y+yb*bit) for x, y in items
                      if (not go_a or last_a[sa] >> xb & 1)
                      and last_b[sb] >> ((y+yb*bit) & mask) & 1]
                if ev:
                    ends[node] = q[0], ev
        out = []
        for x, y, u, w in old.get(v, ()):
            for code, left, right, next_port in extend_symbol(d, q, u):
                a = go_a[sa][left] if go_a else 1
                f = go_b[sb][(y+right*bit) & mask]
                if a and f:
                    target = admit((w, a, f, code))
                    out.append((x+left*bit, y+right*bit, next_port, target))
                    back.setdefault(target, []).append(node)
        if out:
            links[node] = out

    # Remove only vertices that cannot reach any accepting end.
    keep = set(ends)
    todo = list(keep)
    for w in todo:
        for v in back.get(w, ()):
            if v not in keep:
                keep.add(v)
                todo.append(v)
    roots.intersection_update(keep)
    residual = {v: [e for e in links[v] if e[3] in keep] for v in keep if v in links}
    return roots, residual, ends


def included(graph, automaton):
    """Test all reachable products, including cycles of arbitrary length."""
    roots, links, ends = graph
    start, table, last = automaton
    visited = {(q, start) for q in roots}
    todo = list(visited)
    for v, p in todo:
        if v in ends:
            for x, _ in ends[v][1]:
                check(last[p] >> x & 1, "uncovered terminal")
        for x, _, _, w in links.get(v, ()):
            q = table[p][x]
            check(q, "uncovered prefix")
            if (w, q) not in visited:
                visited.add((w, q))
                todo.append((w, q))
    return len(visited)


def verify(db):
    """Induct on the remaining tight gaps, using all legal outer transitions."""
    counts = []
    for n in range(3, 10):
        visited = 0
        for s, y in ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 1)):
            d = int(s != 1) + int(y == 1)
            g = extend(root(s, y), d, 1, tiny(s), tiny(y))
            for k in range(3, min(n, 5)+1):
                dst = db[n-1, min(k, n-1), y] if n > 3 else tiny(y)
                g = extend(g, d, 1 << (k-2), (1, [], []), dst)
                visited += included(g, db[n, k, s])
            extend_symbol.cache_clear()
        counts.append(visited)
    return counts


def caps(data, n, k, s):
    """Decompose all accepts as affine functions of 2**L on singletons or rays."""
    start, go, end = data[n, k, s]

    def paths(q, stack, p):
        check(q not in stack, "unexpected cycle")
        loop = [j for j, v in enumerate(go[q]) if v == q]
        if loop:
            check(len(loop) == 1 and all(v in (0, q) for v in go[q]), "nonterminal loop")
        for h in range(1 << (k-1)):
            if not end[q] >> h & 1:
                continue
            form = [(0, s)]
            for i in range(k-1):
                a = (h >> i) & 1
                c = sum(((v >> i) & 1) << j for j, v in enumerate(p))
                if loop and loop[0] >> i & 1:
                    a += 1
                    c -= 2**len(p)
                form.append((a, c))
            yield len(p), bool(loop), form
        for j, z in enumerate(go[q]):
            if z and z != q:
                yield from paths(z, stack | {q}, p+[j])

    if start:
        yield from paths(start, set(), [])


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def maybe(y, lo, ray):
    """Can a*2**L+c be nonnegative at any allowed L?"""
    return y[0]*2**lo+y[1] >= 0 or (ray and y[0] > 0)


def possible_digit(y, lo, ray):
    # Allow the two tests to hold at different exponents for a safe superset.
    return maybe(y, lo, ray) and maybe(sub((1, -2), y), lo, ray)


def after_growth(xs, lo, ray):
    """Necessary digit relations after a rise from width at least len(xs)."""
    high = {(0, xs[0][1]-i) for i in (0, 1)}
    for t in xs[1:]:
        low = {sub(t, h) for h in high if possible_digit(sub(t, h), lo, ray)}
        # Two output digits of a previous opposite pair differ by at most
        # one modulo b, and the high one now belongs to the next sum.
        high = {(a+c, v+j-c) for a, v in low for c, j in product((-1, 0, 1), repeat=2)
                if possible_digit((a+c, v+j-c), lo, ray)}
    return bool(low)


def forbidden(xs, lo, ray):
    """One disjunct of Cap.Forbidden must hold throughout each class."""
    s, q, u, v, w = xs
    b = 1, -1

    def add(x, y):
        return x[0]+y[0], x[1]+y[1]

    def le(x, y, gap=0):
        # x+gap <= y on the full domain, using the slope on an infinite ray.
        a, c = sub(y, x)
        return (not ray or a >= 0) and a*2**lo+c >= gap

    early = le(s, q, 1) and le(q, b, 2) and le(add(b, q), add(u, s), 2)
    late = (le(b, v) and le(v, u, 2)
            and (le(add(b, w), v, 1) or le(add(add(b, b), v), add(w, u), 1)))
    return "outer" if early else "inner" if late else None


def exclusions(db):
    rows = []
    for n, k, low in ((8, 5, 6), (9, 5, 5), (6, 4, 5)):
        hist = {}
        violations = dict(outer=0, inner=0)
        for s in (1, 2, 3):
            for length, ray, xs in caps(db, n, k, s):
                if length < low and not ray:
                    continue
                lo = max(low, length)
                if k == 5:
                    reason = forbidden(xs, lo, ray)
                    check(reason, "not excluded by either inequality")
                    violations[reason] += 1
                    check(not after_growth(xs, lo, ray), "possible preceding growth")
                # A width-k list of all k opposite sums is symmetric.
                check(not all(maybe(sub(u, v), lo, ray) for u, v in zip(xs, reversed(xs))),
                      "possible overlapping short word")
                hist[lo, ray] = hist.get((lo, ray), 0)+1
        rows.append(dict(gaps=n, pairs=k, minimum_L=low, violations=violations, classes=[
            dict(start_L=l, unbounded=r, count=count) for (l, r), count in sorted(hist.items())]))
    return rows


def can_follow_rise(b, sums):
    """Try every previous high carry, propagating the low carry from outside."""
    states = set()
    for s in range(1, 2*b-1):
        carry, digit = divmod(s, b)
        if digit+1 == sums[0]:
            for i in (0, 1):
                if s+i >= b:
                    states.add((i, carry, s+i-b))
    for x in sums[1:]:
        nxt = set()
        for high, low, z in states:
            right = x-z
            if 0 <= right < b:
                for I, J in product((0, 1), repeat=2):
                    old = right+J*b-low
                    left = old+I-high*b
                    if 0 <= old <= 2*b-2 and 0 <= left < b:
                        nxt.add((I, J, left))
        states = nxt
    return bool(states)


def small_boundary(native, b, pairs, gaps):
    """Enumerate the remaining prefixes at the exact integer maximum."""
    out = subprocess.check_output([native/"five_pairs", str(b), str(pairs), str(gaps),
                                   "--boundary"], text=True)
    xs = []
    records, short = verify_table(b, pairs, gaps-1, out.splitlines(), residual=xs)
    # All widths below 'pairs' were covered by the shorter-word test.
    # The previous word has at least pairs-1 digits, including overlaps.
    for x in xs:
        check(not can_follow_rise(b, x[:-1]), "a maximal prefix can follow a rise")
    check(len(streak(b, witness(b), gaps+1)) == gaps, "small-base lower bound")
    return dict(base=b, pairs=pairs, initial=gaps, after_growth=gaps-1,
                records=records, short_words=short, candidates=len(xs),
                prefixes=sorted({x[:2 if b == 3 else 5] for x in xs}))


def certificate(db):
    counted = verify(db)
    rows = exclusions(db)
    check(len(streak(31, witness(31), 10)) == 9, "exception at L=5")
    return dict(automata=len(db), states=sum(len(a) for _, a, _ in db.values()),
                products_for_n_3_through_9=counted, products=sum(counted), exclusions=rows,
                maxima=[dict(L=5, base=31, initial=9, after_growth=8),
                        dict(minimum_L=6, initial=8, after_growth=7)],
                attainment=["results/five_pairs.json", "results/scale_digits.json"])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="also regenerate the automata")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true", help="replay the local lemmas and counting")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    data = (subprocess.check_output([args.native/"mersenne_caps"], text=True)
            if args.search else DATA.read_text())
    result = certificate(read(data))
    if args.search and args.write:
        DATA.write_text(data)
    else:
        check(DATA.read_text() == data, "automata changed")
    store(REPORT, result, args.search and args.write)
    print(f"Checked {result['automata']} automata, {result['products']} product states", flush=True)
    if args.search:
        small = [small_boundary(args.native, *case) for case in ((3, 4, 5), (15, 7, 15))]
        store(SHORT, small, args.write)
        print("Checked the exact post-growth bounds at 3 and 15", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
