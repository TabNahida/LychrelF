#!/usr/bin/env python3
"""Verify all nonpalindromic ancestors of thirteen specific ordinary words."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import ancestry, base6, ternary  # noqa: E402
from scripts.verify_ternary import SHORT  # noqa: E402

REPORT = ROOT / "results/ordinary_ancestry.json"
SOURCES = [ROOT / "scripts" / f"{name}_ancestry.cpp" for name in ("certify", "audit")]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def targets():
    yield from ((f"W{k}", 3, ternary.phase("", k)) for k in range(6))
    (x, y), center, _ = ternary.phases()[4]
    yield "Z", 3, x+center+y
    for fam in "AB":
        for k in range(3):
            yield f"{fam}{k}", 6, base6.phase("", k, 0, fam)


def compiled_outputs(cases):
    text = "".join(f"{b} {target}\n" for _, b, target in cases)
    with tempfile.TemporaryDirectory() as tmp:
        answers = []
        for path in SOURCES:
            exe = Path(tmp)/path.stem
            subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", path,
                            "-lgmpxx", "-lgmp", "-o", exe], check=True)
            answers.append(subprocess.check_output([exe], text=True, input=text))
        check(answers[0] == answers[1], "inverse solvers disagree")
    lines = iter(answers[0].splitlines())
    for name, b, target in cases:
        check(next(lines) == f"START {b} {target}", "wrong target")
        rows = []
        while (line := next(lines)) != "END":
            d, n, number, w = line.split()
            rows.append((int(d), int(n), int(number), w))
        yield name, b, target, rows
    check(next(lines, None) is None, "extra inverse data")


def digits(b, n):
    word = ""
    while n:
        n, d = divmod(n, b)
        word = str(d)+word
    return word


def controls(b, maximum_digits):
    """All targets below a cutoff. Every possible ancestor is smaller."""
    result = {}
    for value in range(1, b**maximum_digits):
        w = digits(b, value)
        if w == w[::-1]:
            continue
        curr, steps = value, 0
        while curr < b**maximum_digits:
            v = digits(b, curr)
            if v == v[::-1]:
                break
            table = result.setdefault(v, {})
            key = steps, len(w)
            count, least = table.get(key, (0, w))
            table[key] = count+1, min(w, least)
            curr += int(v[::-1], b)
            steps += 1
    return {k: [(d, n, *row) for (d, n), row in sorted(t.items())] for k, t in result.items()}


def stats(b, target, rows):
    check(rows and rows[0] == (0, len(target), 1, target), "missing goal")
    check(sorted({d for d, _, _, _ in rows}) == list(range(rows[-1][0]+1)), "missing depth")
    check(sorted({(d, n) for d, n, _, _ in rows}) == [(d, n) for d, n, _, _ in rows],
          "row order or duplication")
    lengths = Counter()
    for d, length, count, w in rows:
        check(count>0 and length == len(w) and w[0] != "0", "width or count")
        v = w
        for _ in range(d):
            check(v != v[::-1], "palindromic ancestor")
            v = digits(b, int(v, b)+int(v[::-1], b))
        check(v == target and v != v[::-1], "missed target")
        lengths[length] += count
    d, n, _, w = min(rows, key=lambda row: (row[1], row[3]))
    detail = "".join(f"{i} {j} {k} {x}\n" for i, j, k, x in rows)
    return dict(base=b, target=target, maximum_depth=rows[-1][0],
                total=sum(lengths.values()), least=w, digits=n, steps=d,
                by_length=dict(sorted(lengths.items())), rows=len(rows),
                rows_sha256=sha256(detail.encode()).hexdigest())


def run():
    known = {(b, w): data for b, m in ((3, 7), (6, 4)) for w, data in controls(b, m).items()}
    cases = list(targets()) + [("tiny", b, w) for b, w in known]
    tables = {}
    for name, b, w, rows in compiled_outputs(cases):
        if name == "tiny":
            expected = known.pop((b, w))
            check(rows == expected, f"literal enumeration at {b}, {w}")
            independent = [(i, n, *pair) for i, r in enumerate(ancestry.levels(b, w))
                           for n, pair in sorted(r.items())]
            check(independent == expected, f"Python control at {b}, {w}")
            continue
        case = stats(b, w, rows)
        print(name, case["digits"], "digits,", case["steps"], "steps,", case["total"],
              "including the target", flush=True)
        tables[name] = case
    check(not known, "missing tiny cases")
    for key, steps in (("W5", 55), ("Z", 39)):
        check((tables[key]["least"], tables[key]["steps"]) == (SHORT, steps), "short seed")
    z = tables["Z"]["target"]
    for _ in range(16):
        z = ternary.step(z)
    check(z == tables["W5"]["target"], "target inclusion")
    disjoint = {b: sum(v["total"] for k, v in tables.items() if k != "Z" and v["base"] == b)
                for b in (3, 6)}
    sources = SOURCES+[Path(__file__), Path(ancestry.__file__), ROOT/"results/coded_orbits.json"]
    return {"hashes": {p.name: sha256(p.read_bytes()).hexdigest() for p in sources},
            "literal_controls": len(cases)-len(tables), "rows": tables,
            "union_including_targets": disjoint}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = json.dumps(run(), indent=2)+"\n"
    if args.write:
        REPORT.write_text(data)
    check(data == REPORT.read_text(), "ancestry result differs")
