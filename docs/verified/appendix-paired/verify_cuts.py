#!/usr/bin/env python3
"""All paired cut ranks via integer elimination and two independent DFAs."""
import argparse
import csv
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
COUNTS = ROOT.parent / "appendix-equality" / "counts.csv"
CSV = ROOT / "cuts.csv"
INVALID = -1


def check(ok, what):
    if not ok:
        raise ValueError(what)


# State = required number of remaining symbols of 10001, encoded as
# -5 .. -2, or actual distance to the next start, capped at 26.
# INVALID is outside the states used in the calculation.
STATES = tuple(range(-5, -1)) + tuple(range(5, 27))


def read(s, bit):
    if s < 0:
        if bit != (s == -2):
            return INVALID
        return 5 if bit else s+1
    if bit:
        return -5 if s in (24, 26) else INVALID
    return min(s+1, 26)


def stop(odd, s):
    if s < 0:
        return odd and s == -4
    d = 2*s-5+odd
    return d == 24 or d >= 26


def starts():
    p = [{-5}]
    while True:
        t = {read(s, x) for x in (0, 1) for s in p[-1]} - {INVALID}
        if t == p[-1]:
            return p
        check(len(p) < 100, "prefix fixed point")
        p.append(t)


def tails(odd):
    p = [{frozenset(s for s in STATES if stop(odd, s))}]
    while True:
        t = {frozenset(s for s in STATES if read(s, x) in target)
             for x in (0, 1) for target in p[-1]}
        if t == p[-1]:
            return p
        check(len(p) < 100, "suffix fixed point")
        p.append(t)


def dimension(masks):
    # Sparse elimination on columns over Z, choosing a unit among
    # the shortest remaining columns. Zero/duplicate columns removed.
    columns = [dict.fromkeys(sorted(mask), 1) for mask in set(masks) if mask]
    top = len(columns)
    for i in range(top):
        if not any(columns[i:]):
            return i
        _, pos, label = min((len(col), p, k) for p in range(i, top)
                            for col in [columns[p]] for k in col if abs(col[k]) == 1)
        columns[pos], columns[i] = columns[i], columns[pos]
        unit = columns[i][label]
        for v in columns[i+1:]:
            if label not in v:
                continue
            scale = v[label] * unit
            for j, x in columns[i].items():
                v[j] = v.get(j, 0) - scale*x
                if not v[j]:
                    del v[j]
    return top


def measure(left, right):
    between = dimension([a & left for a in right])
    equal, disjoint = [], []
    for c in right:
        zeros = frozenset(s for s in left if read(s, 0) in c)
        ones = frozenset(s for s in left if read(s, 1) in c)
        shifted = frozenset(100+s for s in ones)
        equal.extend((zeros, shifted))
        disjoint.extend((zeros | shifted, ones))
    return between, dimension(equal), dimension(disjoint)


def languages():
    with COUNTS.open(newline="") as src:
        expected = [tuple(map(int, row)) for row in list(csv.reader(src))[1:]]
    # A complemented pair at each noninitial one has two orientations.
    for c in (1, 2):
        v = {-5: 1}
        for n in range(2, 257, 2):
            for odd in range(2):
                if n+odd > 256:
                    continue
                total = sum(w for s, w in v.items() if stop(odd, s))
                item = expected[n+odd-1]
                check(item[0] == n+odd and total == item[3-c], "word count")
            t = {}
            for s, w in v.items():
                for x in (0, 1):
                    j = read(s, x)
                    if j != INVALID:
                        t[j] = t.get(j, 0) + (c if x else 1)*w
            v = t
    check(expected[0] == (1, 0, 0) and len(expected) == 256, "count range")


def validate(raw):
    records = csv.reader(StringIO(raw.decode()))
    check(next(records) == ["odd","full_pairs_left","full_pairs_right","between","split_equal",
                             "split_disjoint"], "columns")
    p = starts()
    check(len(p) == 51 and p[-1] == set(STATES), "all states")
    profiles = []
    count = 0
    for odd in (0, 1):
        q = tails(odd)
        check(len(q) == 37-2*odd and len(q[-1]) == 27, "all suffixes")
        for i, left in enumerate(p, 1):
            for j, right in enumerate(q):
                row = tuple(map(int, next(records)))
                check(row[:3] == (odd, i, j), "indices")
                dims = measure(left, right)
                check(dims == row[3:], "rank")
                count += 1
                for mode, upper in enumerate((26, 26, 28)):
                    off = int(mode == 1)
                    full = i >= 51-off and j >= 36-2*odd-off
                    check(dims[mode] <= upper and (dims[mode] == upper) == full, "plateau")
        profiles.append(dict(odd=odd, prefix=len(p), suffix=len(q)-1,
                             minimum_width=[2*(51+36-2*odd)+odd+d for d in (0, -2, 2)]))
    check(not list(records), "extra indices")
    return dict(cases=count*3, thresholds=profiles)


def cpp(cxx):
    with tempfile.TemporaryDirectory() as d:
        binary = Path(d)/"cuts"
        flags = (["-O3"] if cxx == "g++" else
                 ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
        subprocess.run([cxx, "-std=c++20", "-Wall", "-Wextra", "-Werror",
                        *flags, ROOT/"cuts.cpp", "-o", binary], check=True)
        return subprocess.check_output([binary])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--saved", action="store_true")
    args = p.parse_args()
    if args.saved:
        raw = CSV.read_bytes()
    else:
        raw = cpp("g++")
        check(raw == cpp("clang++"), "native mismatch")
    result = validate(raw)
    languages()
    # Ensure the index and rank checks can fail independently.
    for why, edit in [("rank", b"0,1,0,1,1,1"), ("indices", b"0,1,1,0,0,0")]:
        rows = raw.splitlines(keepends=True)
        rows[1] = edit+b"\n"
        try:
            validate(b"".join(rows))
        except ValueError as e:
            check(str(e) == why, "wrong rejection")
        else:
            raise ValueError("corrupt matrix accepted")
    result["rejected"] = ["rank", "indices"]
    result["words_checked_through"] = 256
    result["sha256"] = {p.name: sha256(p.read_bytes()).hexdigest()
                        for p in (COUNTS, ROOT/"cuts.cpp", Path(__file__))}
    result["sha256"]["cuts.csv"] = sha256(raw).hexdigest()
    report = ROOT/"cuts.json"
    if args.write:
        CSV.write_bytes(raw)
        report.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    check(CSV.read_bytes() == raw and json.loads(report.read_bytes()) == result, "evidence")
    print("Verified", result["cases"], "cut ranks and both counting sequences through width 256")


if __name__ == "__main__":
    main()
