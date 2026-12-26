"""Test all separators and finite middles left by the base-seven exterior scan.

Use --search for both native calculations. The default checks coverage,
the first seams with literal digits, small internal tests and report integrity.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.paired import (  # noqa: E402
    center_scan, exterior_steps, group_choices, group_info, neutral, segment,
)
from scripts import seven_exterior as outside  # noqa: E402
from scripts.decimal_ends import canonical  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.word_exterior import depth_profile, seam_pattern  # noqa: E402

REPORT = ROOT/"results/seven_gaps.json"


def cases(cuts):
    """One joint rotation and carry orientation per new stationary class."""
    pairs = [("001"*g, "100"*g) for g in range(8, 15)]
    pairs += [("001"*g, "110"*g) for g in (8, 10, 12, 14)]
    pairs += [("001"*9, "100101010100111001011000110"),
              ("001"*10, "110110100110110"*2)]
    pairs += [("001"*(3*i), "100110110"*i) for i in (3, 4)]
    pairs += [("000100101011"*i, "110100100110"*i) for i in (2, 3)]
    check(sorted(list(canonical(*x)) for x in pairs) == [x for x in cuts if len(x[0]) > 21],
          "missing neutral pattern")
    return sorted(pairs)


def low_positions(g, j):
    """Indices of the j overflows selected as low shifts, starting from zero."""
    check(1 <= j < g//2, "seam slope")
    return sum(1 << (k*g//j) for k in range(j))


def pattern(bits, mask):
    shifts = iter("L" if mask >> i & 1 else "H" for i in range(bits.count("1")))
    return "".join(next(shifts) if c == "1" else "O" for c in bits)


def jobs(pairs):
    out = []
    for s, c in pairs:
        g = s.count("1")
        # In the odd case a central width of one is excluded by the
        # digit sum, so we never have to enter the final half interval.
        out.extend(("S", s, c, low_positions(g, j)) for j in range(2, g//2))
        if g % 2 == 0:
            uniform = s == "001"*g and c == "110"*g
            if not uniform or g <= 10:
                out.extend(("C", s, c, e) for e in (0, 1))
            if uniform:
                out.append(("U", s, c, 0))
    return out


def request(todo):
    return "".join(f"{k} {s} {c} {v}\n" for k, s, c, v in todo)


def read(text, todo):
    stats = {}
    for row, key in zip(text.splitlines(), todo, strict=True):
        k, s, c, v, work, end = row.split()
        check((k, s, c, int(v)) == key and key not in stats, "job key")
        stats[key] = int(work), int(end)
    return stats


def assemble(pairs, first, primary, audit):
    todo = jobs(pairs)
    a, b = read(primary, todo), read(audit, todo)
    seams, centers, uniform = [], [], []
    for (s, c), line in zip(pairs, first.splitlines(), strict=True):
        bits, j, size, depth = line.split()
        check(bits == s and j == "1", "first seam")
        seams.append(dict(bits=s, carry=c, mask=1, work=int(size), height=int(depth)))
    for key, (work, m) in a.items():
        k, s, c, v = key
        if k == "U":
            n, d = b[key]
            uniform.append(dict(bits=s, carry=c, work=work, height=m, direct=n, direct_height=d))
        else:
            check((work, m) == b[key], "forward versus inverse counts")
            if k == "S":
                seams.append(dict(bits=s, carry=c, mask=v, work=work, height=m))
            else:
                centers.append(dict(bits=s, carry=c, parity=v, vertices=work, edges=m))
    return dict(exterior_sha256=sha256(outside.REPORT.read_bytes()).hexdigest(),
                seams=seams, centers=centers, uniform=uniform)


def search(pairs, folder, cache, threads):
    call = outside.native
    first = call(folder/"decimal_layers", ("7",),
                 "".join(f"{s} {c} 1\n" for s, c in pairs), cache)
    todo = jobs(pairs)
    results = []
    for exe in ("seven_gaps", "audit_seven_gaps"):
        rows = []
        for key in todo:
            rows.append(call(folder/exe, (), request([key]), cache, threads))
        results.append("".join(rows))
    return assemble(pairs, first, *results)


def literal(s, c, mask, work, height):
    """Raw coefficient equations. Count nonleaves when the C++ scan looks ahead."""
    modes = pattern(s, mask)
    if mask == 1:
        check(modes == seam_pattern(s, 1, False), "first low shift")
        depth_profile(7, modes, c, work, height)
        return
    root = neutral(7, modes, c)
    stack = [(root, 0)]
    hits = loops = depth = 0
    while stack:
        x, d = stack.pop()
        children = list(exterior_steps(7, modes, x))
        if not children:
            continue
        hits += 1
        depth = max(depth, d)
        check(depth <= height and hits <= work, "unfinished tree")
        for y in children:
            if not d and y == root:
                loops += 1
            else:
                stack.append((y, d+1))
    check((hits, depth, loops) == (work, height, 1), "independent seam count")


def verify(r, pairs, all_centers=False):
    check(r["exterior_sha256"] == sha256(outside.REPORT.read_bytes()).hexdigest(),
          "different exterior search")
    todo = jobs(pairs)
    ordered = [("S", s, c, 1) for s, c in pairs] + [t for t in todo if t[0] == "S"]
    check(len(ordered) == 73 and len(pairs) == 17, "seam coverage")
    for (_, s, c, mask), row in zip(ordered, r["seams"], strict=True):
        check((s, c, mask) == (row["bits"], row["carry"], row["mask"]), "seam")
        size, depth = row["work"], row["height"]
        check(0 <= depth < size <= 1000000000 and depth <= 111, "seam statistics")
        if mask == 1 or size <= 256:
            literal(s, c, mask, size, depth)
    segment.cache_clear()
    regular = [t for t in todo if t[0] == "C"]
    check(len(regular) == 18, "ordinary centres")
    for (_, s, c, e), row in zip(regular, r["centers"], strict=True):
        check((s, c, e) == (row["bits"], row["carry"], row["parity"]), "centre")
        size = row["vertices"]
        check(row["edges"] == size and 1 <= size <= 1000000, "centre counts")
        if size <= 100 or all_centers:
            stats = center_scan(7, s, c, e, limit=size)
            check(not stats["caps"] and stats["vertices"] == stats["edges"] == size,
                  "independent finite centre test")
            group_info.cache_clear()
            group_choices.cache_clear()
            segment.cache_clear()
    big = [t for t in todo if t[0] == "U"]
    check(len(big) == 4, "uniform centres")
    for (_, s, c, _), row in zip(big, r["uniform"], strict=True):
        check((s, c) == (row["bits"], row["carry"]), "repeated centre")
        check(0 < row["height"] <= row["direct_height"] < 2500 and
              row["height"] < row["work"] <= row["direct"], "repeated centre sizes")
    check(sum(a["work"] for a in r["seams"] if a["mask"] == 1) == 12653 and
          sum(a["work"] for a in r["seams"] if a["mask"] != 1) == 299065242 and
          sum(a["vertices"] for a in r["centers"]) == 976312 and
          sum(a["work"] for a in r["uniform"]) == 549157958 and
          sum(a["direct"] for a in r["uniform"]) == 7331401669, "search totals")
    # Let E be the digit sum at one parameter, D that of one increment.
    # The next two parameters have residues E+D and E+2D.
    for p in {len(s) for s, c in pairs if s.count("1") % 2}:
        q = pow(2, p, 6)
        check({d for e in range(6) for d in range(6) if (e*q-e-d) % 6 == 0 and
               ((e+d)*q-e-2*d) % 6 == 0} == {0}, "central digit residue")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--python-centers", action="store_true")
    ap.add_argument("--threads", type=int, default=6)
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.threads <= 0 or args.write and not args.search:
        ap.error("use positive threads and --search with --write")
    cuts = outside.verify(json.loads(outside.REPORT.read_text()))
    pairs = cases(cuts)
    r = (search(pairs, args.bin_dir, args.cache, args.threads)
         if args.search else json.loads(REPORT.read_text()))
    verify(r, pairs, args.python_centers)
    store(REPORT, r, args.write)
    print("Rejected 73 seams and 11 finite centres, including all 17 new classes")


if __name__ == "__main__":
    main()
