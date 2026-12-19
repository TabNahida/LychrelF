#!/usr/bin/env python3
"""Independent reverse-equation search and coverage check for the two frontiers."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ENGINE = ROOT / "scripts/audit_one_run_frontiers.cpp"
ORIGINAL = ROOT / "scripts/one_run_frontiers.cpp"
INPUT = ROOT / "results/one_run_frontiers.json"
REPORT = ROOT / "results/one_run_frontiers_audit.json"


def check(test, why):
    if not test:
        raise ValueError(why)


def expected():
    """Use explicit divisibilities and endpoint inequalities, independently."""
    for p in range(24, 45, 4):
        for g in range(5, p//2+1, 5):
            if 3*g >= p:
                yield (6, p, g), [1, 2, 3, 4]
    for p in range(2, 47, 2):
        for g in range((p+3)//4, p//2+1):
            if p > 30 and 2*g == p and p % 18:
                continue
            if p % 6:
                yield (10, p, g), [3, 6]
            elif g % 3 == 0:
                yield (10, p, g), [3, 6] if g % 9 else list(range(1, 9))
    for g in (15, 18, 21):
        yield (10, 48, g), list(range(1, 9)) if g == 18 else [3, 6]


def primary():
    data = json.loads(INPUT.read_text())
    check(data["source_sha256"] == sha256(ORIGINAL.read_bytes()).hexdigest(), "source mismatch")
    check(data["verdict"] == "no terminal cuts", "primary search failed")
    answer = {}
    for row, (key, digits) in zip(data["rows"], expected(), strict=True):
        check(key == (row["base"], row["period"], row["growth"]), "missing case")
        check(row["eligible"] == digits, "missing digit")
        check(0 <= row["depth"] <= row["productive"] <= row["expanded"], "counters")
        check(row["patterns"] <= row["expanded"], "unexpanded root")
        for word, stats in row["large_patterns"].items():
            check(len(word) == key[1] and word.count("1") == key[2] and word.endswith("1"),
                  "schedule")
            check(100000 <= stats["expanded"] <= row["expanded"], "large expansion count")
        answer[key] = row["patterns"]
    return answer


def review(output):
    lines = output.splitlines()
    rows = []
    for line, (key, count) in zip(lines, primary().items(), strict=True):
        b, p, g, roots, steps = map(int, line.split())
        check((b, p, g) == key, "audit case mismatch")
        check(count == roots and steps >= roots, "audit root mismatch")
        rows.append(dict(base=b, period=p, growth=g, patterns=roots, visited=steps))
    return dict(source_sha256=sha256(ENGINE.read_bytes()).hexdigest(),
                primary_sha256=sha256(INPUT.read_bytes()).hexdigest(),
                verdict="no terminal cuts", rows=rows)


def compile_audit(target, wide=False):
    compiler = ["clang++", "-DWIDE_CUT"] if wide else ["g++", "-fopenmp"]
    subprocess.run(compiler+["-std=c++20", "-O3", "-Wall", "-Wextra", "-march=native",
                             ENGINE, "-o", target], check=True)


def run(threads, bin_dir=None):
    cases = list(primary())
    lines = {}
    with tempfile.TemporaryDirectory() as tmp:
        for wide in (False, True):
            if bin_dir is None:
                target = Path(tmp) / "audit"
                compile_audit(target, wide)
            else:
                target = bin_dir / (ENGINE.stem + ("_wide" if wide else ""))
            group = [(b,p,g) for b,p,g in cases if (2*p+g*(2 if b==6 else 3)>128)==wide]
            data = "".join(f"{b} {p} {g}\n" for b,p,g in group)
            output = subprocess.check_output([target], input=data, text=True,
                        env=dict(os.environ, OMP_NUM_THREADS=str(threads)))
            lines.update(zip(group, output.splitlines(), strict=True))
    return review("\n".join(lines[key] for key in cases))


def save(report):
    REPORT.write_text(json.dumps(report, indent=2)+"\n")
    print(len(report["rows"]), "cases independently exhausted")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error("positive thread count required")
    save(run(args.threads, args.bin_dir))
