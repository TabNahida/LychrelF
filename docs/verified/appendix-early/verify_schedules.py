#!/usr/bin/env python3
"""Regenerate the three-pair schedule checks by whole-integer arithmetic."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
HIT = {1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 19, 21, 23, 24, 25, 26}
GROW = {5, 7, 9, 13, 15, 17, 22}
SIZE = 18*19*19


def check(ok, error):
    if not ok:
        raise ValueError(error)


def transitions(i):
    a, b, c = i//361+1, i//19 % 19, i % 19
    x = str((a+10*b+100*c) % 1000).zfill(3)[::-1]
    for e in range(2):
        y = str(100*a+10*b+c+e)
        z = sum((int(p)+int(q))*19**k for p, q, k in zip(x, y, [2, 1, 0]))
        yield z-361, x == y[:3], len(y) == 4


def verify(data):
    check(len(data) == SIZE and all(len(p) == 27 for p in data), "shape")
    tight = 0
    for i, row in enumerate(data):
        check(row[0] == row[18] == row[26] == 512 and min(row[12], row[16]) >= 512, "boundary")
        check(min(row) >= 0 and max(row) < 1024, "range")
        for j, m, u in transitions(i):
            right = data[j]
            for t in range(1, 27):
                h, g = t in HIT, t in GROW
                for seen in range(m+1):
                    slack = row[t-1]+40*h-40*seen-(seen != h)-(u != g)-right[t]
                    check(slack >= 0, "clock")
                    tight += int(slack == 0)
    return tight


def source(data):
    out = ["import DecimalPrefix", "", "/-! Generated integer table. Each entry stores",
           "19 rows of 27 ten-bit costs, least significant first. -/",
           "namespace FourPhase.Early", ""]
    packed = [sum(z << (10*t) for t, z in enumerate(p)) for p in data]
    for a in range(1, 19):
        out.append(f"def group{a} : Nat → Nat")
        for b in range(19):
            k = 361*(a-1)+19*b
            word = sum(packed[k+c] << (270*c) for c in range(19))
            out.append(f"  | {b} => {word}")
        out += ["  | _ => 0", ""]
    out.append("def table : Nat → Nat → Nat")
    out += [f"  | {a} => group{a}" for a in range(1, 19)]
    out += ["  | _ => fun _ => 0", "", "end FourPhase.Early"]
    return ("\n".join(out)+"\n").encode()


def counts(raw):
    return [list(map(int, line.split())) for line in raw.splitlines()]


def native(cxx):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"schedules"
        flags = (["-O3"] if cxx == "g++" else
                 ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
        subprocess.run([cxx, "-std=c++20", "-Wall", "-Wextra", "-Werror", *flags,
                        ROOT/"schedules.cpp", "-o", path], check=True)
        return subprocess.check_output([path])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--saved", action="store_true")
    args = p.parse_args()
    path = ROOT/"costs.txt"
    if args.saved:
        raw = path.read_bytes()
    else:
        raw = native("g++")
        check(native("clang++") == raw, "compiler disagreement")
    data = counts(raw)
    tight = verify(data)
    negatives = []
    for k, reason in [(0, "boundary"), (1, "clock")]:
        test = counts(raw)
        test[0][k] = 0
        try:
            verify(test)
        except ValueError as e:
            check(str(e) == reason, "wrong rejection")
            negatives.append(str(e))
        else:
            raise ValueError("damaged table accepted")
    lean = ROOT/"EarlyData.lean"
    table = source(data)
    if args.write:
        lean.write_bytes(table)
        path.write_bytes(raw)
    check(path.read_bytes() == raw and lean.read_bytes() == table, "code or data")
    report = dict(hits=sorted(HIT), growth=sorted(GROW), edges=2*SIZE, steps=26,
                  tight=tight, rejected=negatives, sha256={x.name: sha256(x.read_bytes()).hexdigest()
                    for x in (path, lean, ROOT/"schedules.cpp", Path(__file__))})
    log = ROOT/"schedules.json"
    if args.write:
        log.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    check(json.loads(log.read_bytes()) == report, "report")
    print("Verified 12,996 edges for both clocks and regenerated EarlyData.lean")


if __name__ == "__main__":
    main()
