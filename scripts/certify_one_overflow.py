#!/usr/bin/env python3
"""Complete single-overflow sweeps, with simultaneous forward and reverse distances."""
import hashlib
import json
from math import gcd
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT/"results/one_overflow_census.json"
PROGRAMS = [ROOT/f"scripts/one_overflow_{d}.cpp" for d in ("forward", "reverse")]


def cases():
    # p<=bit_length(b), and the equality b=2^(p-1) is impossible.
    for p in range(3, 15):
        limit = 65536 if p <= 11 else 8192
        for b in range(2**(p-1)+1, limit+1):
            n = b-1
            m = gcd(2**p-1, n)
            step = (n//m)*(m//gcd(m, n//m))
            if step < n:
                yield b, "0"*(p-1)+"1", list(range(step, n, step))


def inputs():
    return "".join(f"{b} {word} {len(ds)} "+" ".join(map(str, ds))+"\n"
                   for b, word, ds in cases())


def compare(left, right):
    rows = []
    for (b, pattern, digits), s, t in zip(cases(), left.splitlines(), right.splitlines(),
                                         strict=True):
        forward, reverse = s.split(), t.split()
        if not (forward[:2] == reverse[:2] == [str(b), pattern] and
                forward[4:] == reverse[4:] and len(forward) == 4+len(digits)):
            raise ValueError(("different distances", b, pattern))
        rows.append([b, len(pattern), *map(int, forward[2:4]+reverse[2:4]+forward[4:])])
    return dict(through_all_periods=8192, through_period_eleven=65536, rows=rows,
                hashes={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in PROGRAMS})


def save(data):
    REPORT.write_text(json.dumps(data, separators=(",", ":"))+"\n")
    print(len(data["rows"]), "completed base-period pairs")


if __name__ == "__main__":
    cases_text = inputs()
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        for source in PROGRAMS:
            target = Path(tmp)/source.stem
            subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-march=native",
                            source, "-o", target], check=True)
            results.append(subprocess.check_output([target], input=cases_text, text=True))
    save(compare(*results))
