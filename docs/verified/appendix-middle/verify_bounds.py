#!/usr/bin/env python3
"""Regenerate the three-pair schedule checks by whole-integer arithmetic."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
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
    check(len(data) == SIZE and all(len(p) == 11 for p in data), "shape")
    tight = 0
    for i, row in enumerate(data):
        check(row[0] == 0, "boundary")
        arcs = list(transitions(i))
        for t in range(1, 11):
            choices = [data[j][t-1]+m for j, m, _ in arcs]
            check(row[t] == max(choices), "clock")
            tight += choices.count(row[t])
    check([max(col) for col in zip(*data)] == [0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7], "maxima")
    return tight


def source(data):
    out = ["import MidBasics", "", "/-! Generated integer table. Each entry stores",
           "19 rows of 11 four-bit counts, least significant first. -/",
           "namespace FourPhase.Middle", ""]
    packed = [sum(z << (4*t) for t, z in enumerate(p)) for p in data]
    for a in range(1, 19):
        out.append(f"def group{a} : Nat → Nat")
        for b in range(19):
            k = 361*(a-1)+19*b
            word = sum(packed[k+c] << (44*c) for c in range(19))
            out.append(f"  | {b} => {word}")
        out += ["  | _ => 0", ""]
    out.append("def table : Nat → Nat → Nat")
    out += [f"  | {a} => group{a}" for a in range(1, 19)]
    out += ["  | _ => fun _ => 0", "", "end FourPhase.Middle"]
    return ("\n".join(out)+"\n").encode()


def counts(raw):
    return [list(map(int, line.split())) for line in raw.splitlines()]


def native(cxx):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"bounds"
        flags = (["-O3"] if cxx == "g++" else
                 ["-O2", "-fsanitize=undefined", "-fno-sanitize-recover=all"])
        subprocess.run([cxx, "-std=c++20", "-Wall", "-Wextra", "-Werror", *flags,
                        ROOT/"bounds.cpp", "-o", path], check=True)
        return subprocess.check_output([path])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--write", action="store_true")
    g.add_argument("--saved", action="store_true")
    args = p.parse_args()
    path = ROOT/"bounds.txt"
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
        test[0][k] += 1
        try:
            verify(test)
        except ValueError as e:
            check(str(e) == reason, "wrong rejection")
            negatives.append(str(e))
        else:
            raise ValueError("damaged table accepted")
    lean = ROOT/"MidData.lean"
    table = source(data)
    if args.write:
        lean.write_bytes(table)
        path.write_bytes(raw)
    check(path.read_bytes() == raw and lean.read_bytes() == table, "code or data")
    report = dict(edges=2*SIZE, steps=10,
                  tight=tight, rejected=negatives, sha256={x.name: sha256(x.read_bytes()).hexdigest()
                    for x in (path, lean, ROOT/"bounds.cpp", Path(__file__))})
    log = ROOT/"bounds.json"
    if args.write:
        log.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    check(json.loads(log.read_bytes()) == report, "report")
    print("Verified 12,996 edges for all ten horizons and regenerated MidData.lean")


if __name__ == "__main__":
    main()
