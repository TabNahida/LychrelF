"""Pointwise bounds for roots and their distinct first images in base five."""
from __future__ import annotations

import argparse
from array import array
import json
from math import prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import quinary as q, quinary_basin as basin, quinary_loop as loop  # noqa: E402
from scripts import quinary_heads as heads, quinary_span as span, quinary_fibers as fiber  # noqa: E402
from scripts.return_seeds import check, step, store  # noqa: E402

REPORT = ROOT/"results/quinary_mass.json"
TIMES = (1, 3, 6, 8, 9, 12, 13, 16, 20, 22, 23, 24, 26, 30, 31, 34, 35, 38, 41, 44, 45,
         46, 49, 52, 53, 56, 57, 60, 64, 66, 67, 68, 71, 73, 75, 78, 79, 82, 86, 88, 89)
# (numerator, denominator, offset) in the bound (p/q)^(D-offset).
RATES = ((73, 20, 625), (221, 100, 1050))


def pairs(x):
    return [a+b for a, b in zip(x, x[::-1])][:len(x)//2]


def along(x, n):
    path = [x]
    for _ in range(n):
        path.append(step(5, path[-1]))
    return path


def recipes():
    """The first three fields are reference word, steps to fixed sums, maximum strip length."""
    yield "1589", tuple(map(int, heads.DIGITS.read_text().splitlines()[0])), 27, 900, 9200
    path = along(tuple(map(int, span.DIGITS.read_text().strip())), max(TIMES))
    for d, t in enumerate(TIMES, 1590):
        check(len(path[t]) == d, "reference width")
        m, size, budget = (9 if t in (8, 9, 38, 60, 82) else 7), 135, 1800
        if t == 1:
            m, size, budget = 16, 900, 5000
        if t in (3, 6):
            m, size, budget = 14, 520, 3500
        if t == 16:
            m, size, budget = 10, 900, 5000
        yield str(d), path[t], m, size, budget
    for line, (_, x) in enumerate(list(q.inputs())[:2], 1):
        path = along(x, 21)
        for i in (17, 20, 21):
            if i == 21 and line == 2:
                continue
            yield f"{line}-{i}", path[i], 14, 150, 3500


def context(path, pos):
    rows = []
    for x, y in zip(path, path[1:]):
        g = len(y)-len(x)
        a, c = loop.boundary(x, y, pos, 5**g)
        rows.append((g, a, c))
    return rows


def task(path, i, j, budget):
    cuts = []
    for (g, a, c), (_, h, d) in zip(context(path, i), context(path, j), strict=True):
        cuts.append((g, a, c, h, d))
    goal = pairs(path[-1])[i:j]
    body = [f"{''.join(map(str, goal))} {len(cuts)} {budget}"]
    body.extend(" ".join(map(str, row)) for row in cuts)
    return goal, cuts, "\n".join(body)+"\n"


def combine(x, y):
    """Convolution of counts by the digit sum modulo two."""
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c


def totals(graph, count):
    """Count distinct sum lists and distinct splits, using only one layer of integers."""
    root, off, raw = graph
    n = len(off)-1
    check(n > 1 and root == n-1 and off[0] == 0 and off[-1] == len(raw) and
          off[1] == 1 and raw[0] == 0, "malformed graph")
    groups = [array("I") for _ in range(count+1)]
    depth = array("I", [0])*n
    for v in range(1, n):
        start, stop = off[v], off[v+1]
        check(start < stop <= len(raw), "bad row")
        if raw[start]:
            check(stop == start+1 and raw[start] == 32, "bad gap")
            groups[0].append(v)
            continue
        check(start+1 < stop, "empty node")
        h = depth[raw[start+1] >> 4]+1
        check(h <= count, "extra layer")
        groups[h].append(v)
        depth[v] = h
    check(depth[root] == count, "incorrect depth")
    values = {v: (1, 0, 1, 0) for v in groups[0]}
    for layer in groups[1:]:
        out = {}
        for v in layer:
            last = u = w = r = s = 0
            for j in range(off[v]+1, off[v+1]):
                arc = raw[j]
                y, a = divmod(arc, 16)
                check(0 < y < v and a <= 8 and arc > last, "edge")
                last = arc
                m = 5-abs(a-4)
                i, k, p, t = values[y]
                if a % 2:
                    i, k, p, t = k, i, t, p
                u += i*m
                w += k*m
                r += p
                s += t
            out[v] = u, w, r, s
        values = out
    return values[root]


def strips(folder, cases, audit):
    """An audit checks provenance of every retained strip, including pruned layers."""
    cmd = [folder/"quinary_entrance", "--audit-strips" if audit else "--strips"]
    raw = subprocess.check_output(cmd, input="".join(t[2] for t in cases).encode())
    data = memoryview(raw).cast("I")

    def read(k):
        nonlocal data
        check(data[0] == 2*k, "wrong strip length")
        g = basin.graph(data[1:])
        data = data[4+len(g[1])+len(g[2]):]
        return g

    for goal, cuts, _ in cases:
        end = read(len(goal))
        if audit:
            v, off, rows = end
            for a in goal:
                check(off[v+1] == off[v]+2 and rows[off[v]] == 0 and
                      rows[off[v]+1] % 16 == a, "terminal sum")
                v = rows[off[v]+1] >> 4
            check(rows[off[v]] == 32 and off[v+1] == off[v]+1, "terminal gap")
            for g, a, c, h, d in reversed(cuts):
                prev = read(len(goal))
                basin.check_layer(end, 2*len(goal), g, prev, (a, c, h, d))
                end = prev
        yield totals(end, len(goal))
    check(not data, "trailing graph")


def build(folder, spec, audit=False):
    name, x, m, size, budget = spec
    path = along(x, m)
    d = len(x)
    ends = [6, d//2] if "-" not in name else [6, 623, d//2]
    # Each strip is surrounded by the original boundary data at every time.
    tasks = [task(path, i, min(i+size, z), budget) for u, z in zip(ends, ends[1:])
             for i in range(u, z, size)]
    return [list(row) for row in strips(folder, tasks, audit)]


def baseline(spec, counts):
    name, x, m, size, budget = spec
    path = along(x, m)
    d = len(x)
    fixed = pairs(x)[:6]
    first = path[1]
    check(any(n % 2 for n in fixed), "first word")
    check(first[0] != 1 or first[-1] != 1, "width ambiguity")
    check(all(z[:6] != z[-6:][::-1] for z in path[1:]), "missing mismatch")
    ends = [6, d//2] if "-" not in name else [6, 623, d//2]
    check(sum((z-u+size-1)//size for u, z in zip(ends, ends[1:])) == len(counts), "strip count")
    parity = (sum(fixed)+(x[d//2] if d % 2 else 0)) % 2
    way, prof = (prod(fiber.sizes(fixed)), 0), (1, 0)
    for a, b, s, t in counts:
        check(a >= s >= 0 and b >= t >= 0 and s+t > 0, "negative count")
        way = combine(way, (a, b))
        prof = combine(prof, (s, t))
    # For a variable strip, allow either parity of its input sum.
    if "-" in name:
        root = context(path, 623)
        check(all(a == 5**g*c-1 for g, a, c in root), "cut not neutral")
        bits = "".join(str(g) for g, _, _ in root)
        carry = "".join(str(c) for _, _, c in root)
        offset = int(name.split("-")[-1])
        check(bits == (q.BITS*2)[offset:offset+m] and
              carry == (q.CASES[0][1]*2)[offset:offset+m], "wrong root")
        return d, min(way), min(prof)
    return d, way[1-parity], prof[1-parity]


def window(i):
    return (q.BITS*2)[i:i+14], (q.CASES[0][1]*2)[i:i+14]


def graph_args(j):
    p, r, _ = RATES[j]
    flags, carry = window((17, 20)[j])
    return f"{flags} {carry} {p*p} {r*r} {1-j}\n"


def check_edges(raw, obj, bits, carry):
    """Check the entire transposed graph, accepting even a valid subgraph."""
    n, e = obj["vertices"], obj["edges"]
    view = memoryview(raw)
    check(len(view) == 8*n+4*(n+1+e), "graph bytes")
    keys = view[:8*n].cast("Q")
    offsets = view[8*n:12*n+4].cast("I")
    arcs = view[12*n+4:].cast("I")
    check(offsets[0] == 0 and offsets[n] == e and len(set(keys)) == n, "cut keys")
    # Decode one chronological cut at a time. Compare the two output digits
    # against the ordinary addition column equations.
    scales = [5**int(b) for b in bits]
    root = 0
    for scale, c in reversed(list(zip(scales, map(int, carry), strict=True))):
        root = root*(2*scale+2)+c+2*(scale*c if scale > 1 else 1-c)
    check(root == keys[0], "wrong neutral cut")
    entries = []
    for key in keys:
        row = []
        for scale in scales:
            code = key % (2*scale+2)
            key //= 2*scale+2
            row.append(code)
        if key:
            raise ValueError("extra coordinate")
        entries.append(bytes(row))
    # For an outgoing pair sum q, a temporal cut and its successor give
    # a single pair sum at the next time or an impossible marker, 255.
    tables = {}
    for scale in set(scales):
        radix = 2*scale+2
        flat = bytearray([255]) * (32*32*19)
        for u in range(radix):
            for v in range(radix):
                a = u//2-1 if scale > 1 else -(u//2)
                b = v//2-1 if scale > 1 else -(v//2)
                for q in range(19):
                    low = q+(u & 1)-5*(v & 1)
                    h = q+5*a-b
                    if 0 <= low < 5 and 0 <= h < 5*scale and h % scale == 0:
                        flat[(q << 10)+(u << 5)+v] = low+h//scale
        tables[scale] = bytes(flat)
    columns = [tables[t] for t in scales]
    for v in range(n):
        if not offsets[v] < offsets[v+1] <= e:
            raise ValueError("empty or invalid row")
        prev = -1
        for edge in sorted(arcs[offsets[v]:offsets[v+1]]):
            u, q = edge >> 5, edge & 31
            if edge <= prev or u >= n or q > 8:
                raise ValueError("duplicate or invalid edge")
            prev = edge
            for lut, a, h in zip(columns, entries[u], entries[v]):
                q = lut[(q << 10)+(a << 5)+h]
                if q > 18:
                    raise ValueError("strip column")
            if q != 4:
                raise ValueError("final pair")
    return offsets, arcs


def audit_powers(raw, obj, j, verbose=False):
    """Unbounded integers throughout. In particular, do not rescale the counts."""
    flags, carry = window((17, 20)[j])
    offsets, arcs = check_edges(raw, obj, flags, carry)
    n = obj["vertices"]
    p, r, _ = RATES[j]
    p, r = p*p, r*r
    # Store each row once. Multiple different labels can link the same vertices.
    weight = [5-abs(q-4) for q in range(9)]
    rows = [tuple(arcs[offsets[i]:offsets[i+1]]) for i in range(n)]
    if j:
        rows = [tuple([e >> 5 for e in row]) for row in rows]
    x = [1]+[0]*(n-1)
    powers = obj["powers"]
    for k in range(len(powers)+64):
        check(x[0] >= powers[min(k, len(powers)-1)], "closed walks")
        if verbose and k % 16 == 0:
            print("checked", flags, k, x[0].bit_length(), flush=True)
        if j:
            y = [sum([x[u] for u in row]) for row in rows]
        else:
            y = [sum([x[e >> 5]*weight[e & 31] for e in row]) for row in rows]
        if k+1 < len(powers):
            x = y
        elif all([b*r >= a*p for a, b in zip(x, y)]):
            return
        else:
            # Trim the full-precision vector at a single fixed length.
            x = [min(a, b*r//p) for a, b in zip(x, y)]
    raise ValueError("no integer witness for the tail")


def program(folder, j):
    raw = subprocess.check_output([folder/"quinary_rates"], text=True, input=graph_args(j))
    return parse(raw)


def parse(raw):
    top, *rest = raw.splitlines()
    v, e = map(int, top.split())
    bounds = []
    for line in rest:
        n, shift, hi, lo, bad, t = map(int, line.split())
        check(n == len(bounds) and 0 <= hi < 1 << 32 and 0 <= lo < 1 << 64
              and shift >= 0 and (bad == 0) == (n == len(rest)-1), "power row")
        bounds.append(((hi << 64) + lo) << shift)
    return dict(vertices=v, edges=e, steps=t, powers=bounds)


def factor(data, j, k):
    """An integer lower bound on root-to-root walks of length k."""
    p, r, _ = RATES[j]
    a = data[j]["powers"]
    if k < len(a):
        return a[k]
    h = 2*(k+1-len(a))
    return -(-(a[-1]*p**h)//r**h)


def best(table, powers, d, j):
    if d < 1589:
        raise ValueError("need at least 1,589 digits")
    answer = 0
    for name, (u, *a) in table.items():
        k, e = divmod(d-u, 2)
        if k < 0 or e or k and "-" not in name:
            continue
        if k == 0:
            answer = max(answer, a[j])
        elif name.endswith("-21"):
            answer = max(answer, a[j]*(1 if j else 5)**k)
        elif name.endswith(("-17", "-20")[j]):
            answer = max(answer, a[j]*factor(powers, j, k))
    return answer


def verify(counts, powers):
    table = {}
    # The fixed trajectories enter proved families. Check the inputs again.
    heads.verify(heads.DIGITS.read_text().splitlines())
    q.verify()
    for spec in recipes():
        name = spec[0]
        table[name] = baseline(spec, counts[name])
    check(list(table) == list(counts) and len(powers) == 2, "case list")
    for j, (p, r, offset) in enumerate(RATES):
        power = powers[j]
        values = power["powers"]
        check(power["edges"] >= power["vertices"] > 1 and
              len(values)-1 <= power["steps"] <= 700, "graph statistics")
        check(values[0] == 1 and all(a*(1 if j else 5) <= b <= (9 if j else 25)**k
              for k, (a, b) in enumerate(zip(values, values[1:]), 1)), "walk counts")
        check(p**10000 > r**10000 * 5**(4927 if j else 8044), "exponent")
        phase = (17, 20)[j]
        covered = set()
        for line in (1, 2):
            d, *mass = table[f"{line}-{phase}"]
            check(d % 2 == line-1, "parity")
            for k, n in enumerate(values):
                width = d+2*k
                check(mass[j]*n*r**(width-offset) > p**(width-offset), "rate prefix")
            # The final entry scales at least as fast as the desired bound.
            covered.update(range(d, 1718, 2))
        # For the short remaining odd widths, insert k pairs of sum four.
        for d in range(1589, 1718):
            if d not in covered:
                check(best(table, powers, d, j)*r**(d-offset) > p**(d-offset),
                      "short width "+str(d))
    report = dict(base=5, minimum_width=1589, rates=[list(t) for t in RATES],
                  strips=counts, circuits=powers,
                  lower={str(d): [best(table, powers, d, j) for j in range(2)]
                         for d in (1589, 1590, 1600, 1700, 2000, 3000)})
    return table, report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    ap.add_argument("--search", action="store_true", help="recompute C++ graphs and powers")
    ap.add_argument("--audit", action="store_true", help="also reconstruct all finite strips in Python")
    ap.add_argument("--audit-powers", action="store_true",
                    help="slow independent graph and arbitrary-precision walk check in Python")
    ap.add_argument("--width", type=int, help="print the two lower bounds at this input width")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.audit or args.search:
        counts = {s[0]: build(args.bin_dir, s, args.audit) for s in recipes()}
        powers = [program(args.bin_dir, j) for j in range(2)]
    else:
        if args.write:
            ap.error("use --search or --audit to update the certificate")
        obj = json.loads(REPORT.read_text())
        counts, powers = obj["strips"], obj["circuits"]
    table, report = verify(counts, powers)
    if args.audit_powers:
        for j, obj in enumerate(powers):
            raw = subprocess.check_output([args.bin_dir/"quinary_rates", "--graph"],
                                          input=graph_args(j).encode())
            audit_powers(raw, obj, j, True)
    store(REPORT, report, args.write)
    print("Verified rate comparisons at every input width from 1,589")
    if args.width is not None:
        for j, label in enumerate(("roots", "first images")):
            value = best(table, powers, args.width, j)
            if value.bit_length() < 14000:
                print(label, ">=", value)
            else:
                print(label, ">= 2^"+str(value.bit_length()-1))


if __name__ == "__main__":
    main()
