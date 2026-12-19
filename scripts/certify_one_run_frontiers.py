#!/usr/bin/env python3
"""Run whole-schedule one-run exclusions. Only completed rows enter the report."""
import argparse
import hashlib
import json
from math import gcd
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "scripts/one_run_frontiers.cpp"
REPORT = ROOT / "results/one_run_frontiers.json"


def cases():
    for base, low, high in ((6, 24, 44), (10, 2, 48)):
        for p in range(low, high+1):
            divisor = gcd(2**p-1, base-1)
            for g in range(1, p//2+1):
                if g*base.bit_length() < p:
                    continue
                if base == 10 and p == 48 and g == 12:
                    # This case exceeded the resource limit. No verdict.
                    continue
                digits = [d for d in range(1, base-1)
                          if (2**p-1)*d % (base-1) == 0 and g*d % divisor == 0]
                # The theorem for alternating digits covers maximal growth.
                # Keep the pre-existing finite checks through p=30 as controls.
                if base == 10 and p > 30 and g*2 == p and digits == [3, 6]:
                    continue
                if digits:
                    yield base, p, g, digits


def audit_output(text, p, g):
    lines = text.splitlines()
    if not lines or not lines[-1].startswith("total "):
        raise ValueError("incomplete run")
    result = {}
    for line in lines:
        bits, *values = line.split()
        if len(values) != 5 or bits in result:
            raise ValueError("unexpected row")
        patterns, active, expanded, productive, depth = map(int, values)
        if patterns != active or (bits != "total" and
            (len(bits) != p or bits.count("1") != g or active != 1)):
            raise ValueError("pattern mismatch")
        result[bits] = dict(patterns=patterns, expanded=expanded,
                            productive=productive, depth=depth)
    return dict(**result.pop("total"), large_patterns=result)


def compile_engine(source, exe, wide=False):
    args = ["clang++", "-DWIDE_CUT"] if wide else ["g++", "-fopenmp"]
    subprocess.run(args+["-O3", "-std=c++20", "-Wall", "-Wextra", "-march=native",
                         source, "-o", exe], check=True)


def width(b, p, g):
    return 2*p + (2 if b == 6 else 3)*g


def summary(rows):
    return dict(source_sha256=hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
                verdict="no terminal cuts", rows=rows)


def run(threads, bin_dir=None):
    env = dict(os.environ, OMP_NUM_THREADS=str(threads))
    with tempfile.TemporaryDirectory() as tmp:
        if bin_dir is None:
            engines = [Path(tmp) / name for name in ("frontiers", "wide")]
            for i, exe in enumerate(engines):
                compile_engine(SOURCE, exe, i)
        else:
            engines = [bin_dir / (SOURCE.stem + suffix) for suffix in ("", "_wide")]
        rows = []
        for b, p, g, digits in cases():
            print(b, p, g, flush=True)
            exe = engines[width(b, p, g) > 128]
            raw = subprocess.check_output([exe, str(b), str(p), str(g)], text=True, env=env)
            rows.append(dict(base=b, period=p, growth=g, eligible=digits,
                             **audit_output(raw, p, g)))
    return summary(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("positive thread count required")
    report = run(args.threads, args.bin_dir)
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(len(report["rows"]), "complete period and growth cases")
