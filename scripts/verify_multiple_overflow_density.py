#!/usr/bin/env python3
"""Literal columns, residue counts and face crossings for the multiple-overflow sieve."""
from collections import Counter
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.inward_sieve import InwardSieve, add, sub, scale, times

REPORT = ROOT / "results/multiple_overflow_density.json"


def check(condition, what):
    if not condition:
        raise ValueError(what)


def schedule(s):
    return tuple(v for size in s.gaps for v in [0]*size+[1])


def columns(b, pattern, state):
    """Compute all successors directly from the chronological column additions.

    Guess a high bit in each row. The low carry outputs disappear modulo
    b, leaving a congruence for the first sum. Run the actual additions
    for every solution in [0,2b-2]. The matrix sieve is not used here.
    """
    D = 2**pattern.count(0)-1
    common = gcd(D, b)
    radix = b//common
    inv = pow(D//common, -1, radix)
    first = not state
    old = state or ((0, 0),)*len(pattern)
    result = []
    for trial in product(*[(1,) if first and v else (0, 1) for v in pattern]):
        offset = 0
        for bit, (low, extra), f in zip(pattern, old, trial):
            if bit:
                offset += low+extra+f
            else:
                offset = 2*offset+low+f
        if offset%common:
            continue
        root = -(offset//common)*inv%radix
        for q0 in range(root, 2*b-1, radix):
            q = q0
            cut = []
            for bit, (low, extra), f in zip(pattern, old, trial):
                C, x = divmod(q+low, b)
                if bit:
                    value = q-b*f
                    y = extra+f
                    if value < -1 or value >= b:
                        break
                else:
                    value = f
                    y = q+f-b*extra
                if not int(first) <= y < b:
                    break
                cut.append((C, value))
                q = x+y
            else:
                if q == q0:
                    result.append(tuple(cut))
    return sorted(result)


def cuts(s, A, t, C):
    """Convert back to ordinary low/high bits and overflow bit/offset."""
    for H in product(*(range(l) for l in s.lengths)):
        U = s.divide(sub(A, H[-1:]+H[:-1]))
        if U is None:
            continue
        code = []
        for i, size in enumerate(s.gaps):
            j = (i+1)%s.g
            for bit in reversed(range(size)):
                code.append(((t[j]>>bit)&1, (H[i]>>bit)&1))
            code.append((C[j], U[j]-C[j]))
        yield tuple(code)


def raw_replay(s, n, depth):
    pattern = schedule(s)
    nodes = [(s.W, scale(n, s.ones), s.zeros, s.ones)]
    out = columns(n+1, pattern, ())
    check(out == sorted(cuts(s, *nodes[0][1:])), "exterior")
    den = s.D
    counts = [1]
    controls = 1
    for _ in range(depth):
        nxt = []
        for x, A, t, C in nodes:
            literal = []
            for state in cuts(s, A, t, C):
                literal.extend(columns(n+1, pattern, state))
                controls += 1
            edges = list(s.children(n, x, den, A, t))
            prediction = [v for _, B, z, c in edges for v in cuts(s, B, z, c)]
            check(sorted(literal) == sorted(prediction), ("inward", s.gaps, n, x))
            nxt.extend(edges)
        den *= s.D
        counts.append(len(nxt))
        nodes = nxt
    return counts, controls


def residue_check(gaps, depth, samples=None):
    s = InwardSieve(gaps)
    modulus = s.D**depth
    count = 0
    rows = []
    for k in range(modulus):
        freq = s.counts(k, depth)
        if samples is None or k in samples:
            n = modulus*(10*s.L*s.D*2**depth)+k
            raw, controls = raw_replay(s, n, depth)
            check(raw == freq, "fixed residues")
            count += controls
        rows.append(freq)
    for i in range(depth):
        step = s.D**i
        for k in range(step):
            trial = rows[k::step]
            check(sum(r[i+1] for r in trial) == len(trial)*rows[k][i], "mean")
            check(all(r[i] == rows[k][i] for r in trial), "prefix")
    return dict(gaps=gaps, depth=depth, modulus=modulus, literal_checks=count,
                population=dict(sorted(Counter(r[-1] for r in rows).items())))


def full_grid(s, x, den, depth):
    """Enumerate all unfiltered real paths at exact rational coordinates."""
    paths = {(): x}
    for i in range(1, depth+1):
        paths = {word+(r,): y for word, u in paths.items() for y, r in s.points(u, den)}
        den *= s.D
        check(len(paths) == s.D**i, "path count")
        for j in range(s.g):
            check(len({y[j] for y in paths.values()}) == len(paths), "coordinate separates")
        expected = scale((-1)**i, times(s.R, x, i))
        for y in paths.values():
            error = sub(times(s.Q, y, i), scale(s.D**i, expected))
            check(not any(a%den for a in error), "real grid")
    return paths


def local_words(s, x, den, depth, parameter):
    """Give every path the class of A it actually requires."""
    out = {}
    modulus = s.D**depth
    one = s.ones
    shift = scale(pow(s.L, -1, modulus), s.Q(times(s.R, one, s.g-1)))
    maxima = 0
    for k in range(modulus):
        A = scale(k, one)

        def words(key, t):
            rows = [((), x, key, t)]
            d = den
            for _ in range(depth):
                nxt = []
                for path, y, B, old in rows:
                    for z, r in s.points(y, d):
                        step = s.update(parameter, B, old, r)
                        if step:
                            nxt.append((path+(r,), z, *step))
                d *= s.D
                rows = nxt
            return {w for w, *_ in rows}

        group = words(A, s.zeros)
        check(words(sub(A, shift), one) == group, "starting carry compensation")
        check(out.keys().isdisjoint(group), "unique class")
        out.update({word: k for word in group})
        maxima = max(maxima, len(group))
    check(out.keys() == full_grid(s, x, den, depth).keys(), "all symbols realized")
    return out, maxima


def face_check(gaps, depth, index):
    """Locate an exact grid crossing and compare the two adjacent models."""
    s = InwardSieve(gaps)
    basis = [tuple(int(i == j) for i in range(s.g)) for j in range(s.g)]
    mat = [tuple(times(lambda x: s.J(s.R(x)), e, k) for e in basis)
           for k in range(1, depth+1)]
    normals = [(k+1, i, tuple(v[i] for v in row)) for k, row in enumerate(mat)
               for i in range(s.g)]
    target = next(f for k, i, f in normals if (k, i) == (depth, index))

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y))

    for trial in range(2, 40):
        unit = 1009**s.g
        x = tuple(unit*(trial+j)//(2*trial+3*s.g) for j in range(s.g))
        total = dot(target, x)
        den = unit*target[0]
        point = add(scale(target[0], x),
                    scale(((total+unit//2)//unit)*unit-total, basis[0]))
        if not all(0 < a < den for a in point):
            continue
        hits = [(k, i) for k, i, f in normals if not dot(point, f)%den]
        if hits == [(depth, index)]:
            break
    else:
        raise ValueError("could not isolate face")
    shift = 2+max(f[0] for _, _, f in normals)
    low, high = [add(scale(shift, point), scale(sign, basis[0])) for sign in (-1, 1)]
    left, m1 = local_words(s, low, den*shift, depth, 17)
    right, m2 = local_words(s, high, den*shift, depth, 17)
    a, = left.keys()-right.keys()
    b, = right.keys()-left.keys()
    check(all(left[w] == right[w] for w in left.keys() & right.keys()), "other paths")
    check(a[:-1] == b[:-1] and left[a] != right[b], "different final residues")
    delta = sub(a[-1], b[-1])
    v = s.Q(basis[index])
    check(delta in (v, scale(-1, v)), "face displacement")
    return dict(gaps=gaps, depth=depth, coordinate=index, paths=len(left),
                classes=[left[a], right[b]], peaks=[m1, m2])


def period_five():
    s = InwardSieve((2, 1))
    expected = [s.counts(n, 1)[1] for n in range(7)]
    check(expected == [0, 3, 0, 0, 1, 1, 2], "period-five table")
    records = json.loads((ROOT/"results/short_periods.json").read_text())["rows"]
    old = [r for r in records if r[1] == "00101"]
    check([x[0] for x in old] == list(range(962, 2000001, 961)), "coverage")
    sizes = Counter()
    for b, _, v, edges, *_ in old:
        k = (b-1)//961
        reason = s.excludes(b, 1)
        check(reason == (k%7 not in {2, 3, 4, 6}), "residue")
        # From the older, unfiltered forward search, compare the number
        # of vertices when no second-layer cut is admitted.
        terminal = 1+(2 if not k%7 else 1)
        check((v == terminal and edges == terminal-1) == reason, ("prior search", b))
        sizes["excluded" if reason else "open"] += 1
    return dict(symbols=expected, prior_rows=len(old), **sizes)


def verify():
    excluded = []
    for gaps in [(1, 1), (2, 1, 1), (1, 3)]:
        try:
            InwardSieve(gaps)
        except ValueError:
            excluded.append(gaps)
        else:
            raise ValueError("singular schedule accepted")
    samples = {0, 1, 2, 3, 5, 12, 28, 30}
    rows = [residue_check((2, 1), 3), residue_check((1, 2), 2),
            residue_check((4, 1), 2, samples), residue_check((3, 2), 1),
            residue_check((2, 2, 1), 1), residue_check((3, 1, 1), 1),
            residue_check((4, 1, 1, 1), 1, samples)]
    faces = [face_check(gaps, d, i) for gaps, d in
             (((2, 1), 2), ((2, 1), 3), ((2, 2, 1), 1), ((3, 1, 1), 1))
             for i in range(len(gaps))]
    return dict(rows=rows, literal_checks=sum(r["literal_checks"] for r in rows),
                residues=sum(r["modulus"] for r in rows), faces=faces,
                outside_hypotheses=excluded, period_five=period_five())


if __name__ == "__main__":
    report = verify()
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(report["literal_checks"], report["residues"], len(report["faces"]), report["period_five"])
