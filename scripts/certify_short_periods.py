#!/usr/bin/env python3
"""Two unrestricted-width searches for the smallest bases at periods 4, 5 and 6."""
from hashlib import sha256
import json
from math import gcd
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.one_run_cuts import necklaces

LIMITS = {4: 5000, 5: 2000000, 6: 200}
REPORT = ROOT / "results/short_periods.json"
SOURCES = [ROOT / f"scripts/short_period_{name}.cpp" for name in ("sums", "digits")]


def cases():
    for p, high in LIMITS.items():
        # A digit i*n/m with 0<i<m requires m | i*g*(n/m). Thus some
        # prime q | m divides g or n/m. In the second case q^2 | n.
        # Schedule only the corresponding progressions, then filter exactly.
        divisors = {q for q in range(2, 2**p) if (2**p-1) % q == 0}
        primes = {q for q in divisors if all(q % x for x in divisors if x < q)}
        steps = {q if q <= 2*p//3 else q*q for q in primes}
        for b in sorted({n+1 for s in steps for n in range(s, high, s) if n >= 3}):
            n = b-1
            m = gcd(2**p-1, n)
            if m == 1:
                continue
            for g in range(1, (2*p//3 if b == 4 else p//2)+1):
                if g*b.bit_length() < p:
                    continue
                digits = [d for d in range(n//m, n, n//m) if d*g % m == 0]
                if digits:
                    for bits in necklaces(p, g):
                        yield b, "".join(map(str, bits)), digits


def inputs():
    return "".join(f"{b} {s} {len(ds)} "+" ".join(map(str, ds))+"\n" for b, s, ds in cases())


def compare(output1, output2):
    rows = []
    for (b, bits, ds), a, z in zip(cases(), output1.splitlines(), output2.splitlines(),
                                   strict=True):
        x, y = a.split(), z.split()
        if not (x[:2] == y[:2] == [str(b), bits] and x[4:] == y[4:] and len(x) == len(ds)+4):
            raise ValueError(("different first distances", b, bits))
        n, e, m, f = map(int, x[2:4]+y[2:4])
        if not 0 < n <= m or e < n-1 or f < m-1:
            raise ValueError(("invalid search size", b, bits))
        rows.append([b, bits, n, e, m, f, *map(int, x[4:])])
    return dict(limits=LIMITS, sources={s.name: sha256(s.read_bytes()).hexdigest()
                                       for s in SOURCES}, rows=rows)


def save(result):
    REPORT.write_text(json.dumps(result, separators=(",", ":"))+"\n")
    print(len(result["rows"]), "complete schedules")
    for row in result["rows"]:
        if any(row[6:]):
            print(row)


if __name__ == "__main__":
    text = inputs()
    with tempfile.TemporaryDirectory() as directory:
        output = []
        for source in SOURCES:
            exe = Path(directory)/source.stem
            subprocess.run(["g++", "-std=c++20", "-O3", "-Wall", "-Wextra", "-march=native",
                            source, "-o", exe], check=True)
            output.append(subprocess.check_output([exe], input=text, text=True))
    save(compare(*output))
