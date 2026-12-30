"""Reproduce decimal visit bounds. Python independently checks the small
forest and the integer examples. The large trees use the standalone C++
reader, which does not link either generator or the packing code.
"""
from __future__ import annotations

import argparse
from hashlib import file_digest
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, step, store  # noqa: E402

RESULT = ROOT / "results/decimal"
ENGINE = ROOT / "build/native"
WEIGHT = 11
WINDOW = 97
# Generation budgets. Only the reader decides whether the output is a proof.
CELLS = {8: 70_000_000, 9: 240_000_000, 10: 750_000_000, 11: 2_850_000_000}
EARLY = (1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 18, 19)
XZ = RESULT / f"weight{WEIGHT}.bin.xz"


def digest(path):
    with path.open("rb") as f:
        return dict(bytes=path.stat().st_size, sha256=file_digest(f, "sha256").hexdigest())


def image(q, bit):
    # Ordinary integer evaluation, even for a short number padded with zeros.
    left = sum(d * 10**j for j, d in enumerate(q))
    right = bit + sum(d * 10**j for j, d in enumerate(reversed(q)))
    k = len(q)
    a = str(left).zfill(k)[::-1][:k]
    b = str(right)[:k]
    check(len(b) == k and b[0] != "0", "lost leading digit")
    return tuple(int(x)+int(y) for x, y in zip(a, b)), a == b


def small_forest(data: bytes, visits: int, *, even=False):
    """Separate recursive checker for the demonstration (depth at most 3)."""
    stream = iter(data)

    def parse(q, leaves):
        byte = next(stream, None)
        check(byte is not None and (byte == 255 or (q and byte < 224)), "invalid node")
        if byte != 255:
            leaves.append((q, byte))
            return byte, {}
        check(len(q) < 3, "demo depth")
        children = {s: parse(q+(s,), leaves) for s in range(int(not q), 19)}
        return min(v[0] for v in children.values()), children

    def lookup(tree, z):
        for digit in z:
            if not tree[1]:
                break
            tree = tree[1][digit]
        return tree[0]

    previous = (0, {})
    minima = []
    for _ in range(visits):
        leaves = []
        level = parse((), leaves)
        for q, t in leaves:
            for bit in (0, 1):
                z, match = image(q, bit)
                shorter = lookup(previous, z)
                bound = shorter if match else max(shorter, lookup(level, z))
                check(t <= 1+bound, "invalid visit bound")
        # Even sums restrict only the starting leaf. Check every edge above.
        minima.append(min(t for q, t in leaves if all(d % 2 == 0 for d in q))
                      if even else level[0])
        previous = level
    check(next(stream, None) is None, "trailing bytes")
    return tuple(minima)


def read_price(data, word):
    """Query a single leaf in an already checked preorder density tree."""
    return prefix_price(data, (word[j]+word[-1-j] if j < len(word) else 0 for j in range(37)))


def prefix_price(data, sums):
    """Require that the given prefix alone reaches a leaf. No implied padding."""
    sums = iter(sums)
    i = 0
    for j in range(37):
        if i >= len(data):
            raise ValueError("truncated tree")
        if data[i] != 255:
            return data[i]
        i += 1
        digit = next(sums, -1)
        check(int(j == 0) <= digit <= 18, "incomplete or invalid price prefix")
        skip = digit - int(j == 0)
        while skip:
            # Each skipped branch adds exactly 19 more pending nodes.
            end = i+skip
            if end > len(data) or end < i:
                raise ValueError("invalid subtree size")
            skip = 19*data.count(b"\xff", i, end)
            i = end
    raise ValueError("overlong path")


def trace(n, steps):
    word = tuple(map(int, str(n)))
    visits = []
    for j in range(steps+1):
        if word == word[::-1]:
            visits.append(j)
        if j < steps:
            word = step(10, word)
    return word, visits


def examples():
    _, times = trace(10000, 18)
    _, incl = trace(10001, 17)
    check(len(times) == 11 and times[3::5] == [4, 12] and times[-1] == 18, "sharpness")
    check(incl == [i-1 for i in times], "inclusive")
    for hits, t in enumerate(EARLY[:-1], 1):
        check(hits <= t and 8*hits <= 5*t+12 and 3*hits <= t+15, "early envelope")
    return {"10000": times, "10001": incl}


def run(binary, *args, source=None, output=None):
    with (source or Path(os.devnull)).open("rb") as inp:
        command = [str(ENGINE / binary), *map(str, args)]
        if output is None:
            result = subprocess.run(command, stdin=inp, capture_output=True, text=True)
            check(result.returncode == 0, binary + ": " + result.stderr[-500:])
            return result.stdout
        with output.open("wb") as out:
            subprocess.run(command, stdin=inp, stdout=out, check=True)


def audit(path, *args):
    lines = run("audit_decimal_window", path, *args).splitlines()
    fields = ("index", "bound", "branches", "leaves", "depth", "edge_checks")
    rows = [dict(zip(fields, map(int, line.split()), strict=True)) for line in lines]
    check(len(rows) == (1 if args[0] == "density" else args[0]), "incorrect levels")
    check(sum(r["branches"]+r["leaves"] for r in rows) == path.stat().st_size, "coverage")
    return dict(**digest(path), levels=rows)


def demo(work):
    file = work / "demo.bin"
    run("decimal_window", 12, EARLY[-1], 500, output=file)
    report = audit(file, 12, EARLY[-1])
    check(small_forest(file.read_bytes(), 12) == EARLY, "Python demo")
    check(tuple(row["bound"] for row in report["levels"]) == EARLY, "C++ demo")
    report["examples"] = examples()
    cases = [
        (b"\xff"+bytes([2])*18, (1, 2), "invalid local bound"),
        (b"\xff"+bytes(18), ("density", WEIGHT, 1, 100), "invalid local bound"),
        (b"\xff"+bytes(17), (1, 1), "truncated"),
        (b"\xff"+bytes(19), (1, 1), "trailing"),
        (bytes(1), (1, 1), "invalid leaf"),
    ]
    for data, args, reason in cases:
        path = work / "invalid.bin"
        path.write_bytes(data)
        try:
            audit(path, *args)
        except ValueError as err:
            check(reason in str(err), "wrong failure")
        else:
            raise ValueError("accepted a corrupt certificate")
    report["negative_controls"] = len(cases)
    return report


def reduce_tree(mode, w, old, new):
    run("reduce_decimal_density", w, old.stat().st_size+1, mode, source=old, output=new)


def expand(archive, file):
    with lzma.open(archive) as src, file.open("wb") as dest:
        shutil.copyfileobj(src, dest)


def regenerate(work):
    raw = work / "seventh.txt"
    expand(ROOT / "docs/verified/appendix-seventh/seventh.txt.xz", raw)
    for w in range(8, WEIGHT+1):
        previous, raw = raw, work / f"raw{w}.bin"
        run("decimal_density", w, CELLS[w], "text" if w == 8 else "binary",
            source=previous, output=raw)
        audit(raw, "density", w, 1, 11*w-18)
        if w == 8:
            pruned = work / "pruned8.bin"
            reduce_tree("prune", w, raw, pruned)
            raw = pruned
    least, packed = work / "least.bin", work / "rebuilt.bin"
    reduce_tree("least", WEIGHT, raw, least)
    reduce_tree("pack", WEIGHT, least, packed)
    return packed


def density(work, rebuild):
    packed, tree = work / "hints.bin", work / "price.bin"
    expand(XZ, packed)
    if rebuild:
        check(digest(regenerate(work)) == digest(packed), "packed proof changed")
    reduce_tree("unpack", WEIGHT, packed, tree)
    cap = 11*WEIGHT-18
    result = audit(tree, "density", WEIGHT, 1, cap)
    result.update(packed=digest(packed), archive=digest(XZ), weight=WEIGHT, intercept=cap)
    word, times = trace(196, 10_000)
    check(not times, "unexpected palindrome on 196")
    data = tree.read_bytes()
    price = read_price(data, word)
    check(read_price(data, (1, 0, 0, 0, 0)) == cap, "sharp price")
    result["196"] = dict(steps=10_000, digits=len(word), hits=len(times),
                         price=price, offset=10_000-price)
    return result


def window(work, existing=None):
    path = existing or work / "window.bin"
    if not existing:
        run("decimal_window", 13, WINDOW, 780_000_000, output=path)
    report = audit(path, 13, WINDOW)
    check([r["bound"] for r in report["levels"]] == [*EARLY[:-1], 53, WINDOW], "visit times")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--density", action="store_true", help="unpack and independently audit all prices")
    parser.add_argument("--rebuild", action="store_true", help="regenerate the density proof from weight seven")
    parser.add_argument("--window", action="store_true", help="generate and check the large 13-visit forest")
    parser.add_argument("--forest", type=Path, help="audit a previously generated 13-visit forest")
    parser.add_argument("--keep", type=Path, help="retain intermediate files in this working directory")
    parser.add_argument("--write", action="store_true", help="replace the selected verification reports")
    args = parser.parse_args()
    if args.write:
        RESULT.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp:
        work = args.keep or Path(temp)
        work.mkdir(parents=True, exist_ok=True)
        store(RESULT / "demo.json", demo(work), args.write)
        print("Checked the early visit bounds, equality cases and negative controls.")
        if args.density or args.rebuild:
            report = density(work, args.rebuild)
            store(RESULT / "density.json", report, args.write)
            print("Checked weight", WEIGHT, "and the first 10,000 additions from 196.")
        if args.window or args.forest:
            report = window(work, args.forest)
            store(RESULT / "window.json", report, args.write)
            print("The thirteenth hit requires at least", WINDOW, "steps.")


if __name__ == "__main__":
    main()
