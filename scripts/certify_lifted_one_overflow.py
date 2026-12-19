#!/usr/bin/env python3
"""Compare the two exact single-overflow searches at periods 3, 5, 7."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.verify_short_periods import check_seed

ENGINES = [ROOT/"scripts"/f"{prefix}lifted_one_overflow.cpp" for prefix in ("", "audit_")]
REPORT = ROOT/"results/lifted_one_overflow.json"
LIMITS = {3: 10**9, 5: 10**9, 7: 16129000001}


def require(test, why):
    if not test:
        raise ValueError(why)


def ranges():
    for p, limit in LIMITS.items():
        total = (limit-1)//(2**p-1)**2
        chunk = (total+3)//4 if p == 3 else total
        for first in range(1, total+1, chunk):
            yield p, first, min(first+chunk-1, total)


def candidates(p, first, last):
    B = 2**p-1
    # The even numerators share a class. Odd numerators are all units.
    step = lambda j: 2 if j%2 == 0 else (2-2*pow(j, -1, B)) % B
    return sum((last-step(j))//B - (first-1-step(j))//B for j in range(1, B))


def compare(job, primary, audit):
    p, first, last = job
    B = 2**p-1
    expected = candidates(*job)
    lines, other = primary.splitlines(), audit.splitlines()
    require(lines and other and lines[-1].startswith("range ") and other[-1].startswith("range "),
            "unfinished range")
    a, x = [list(map(int, line.split()[1:])) for line in (lines[-1], other[-1])]
    require(a[:4] == x[:4] == [*job, expected], "coverage")
    require(len(a) == 7 and len(x) == 6 and a[-1] == x[-1] == len(lines)-1 == len(other)-1,
            "witness count")
    require(a[4]+a[5] >= expected and x[4] >= expected, "step totals")
    back = {}
    for line in other[:-1]:
        name, b, d, w = line.split()
        key = int(b), int(d)
        require(name == "found" and key not in back, "duplicate hit")
        back[key] = int(w)
    seeds = []
    for line in lines[:-1]:
        name, *values = line.split()
        b, j, d, w, *seed = map(int, values)
        k, rem = divmod(b-1, B*B)
        require(name == "witness" and first <= k <= last and not rem, "base")
        require(0 < j < B and d == j*k*B and (j*k-4*(j//2)) % B == 0, "numerator")
        require(back.pop((b,d)) == w and 2*w == len(seed), "independent width")
        word = "0"*(p-1)+"1"
        mismatches = check_seed(b, tuple(map(int, word)), d, seed)
        seeds.append(dict(base=b, schedule=word, digit=d, width=w,
                          mismatch_depths=mismatches, seed=seed))
    require(not back, "missing hit")
    return dict(period=p, first=first, last=last, targets=expected, inward=a[4],
                outward=a[5], audit=x[4], hits=a[-1]), seeds


def combine(outputs):
    stats, seeds = [], []
    for job, pair in zip(ranges(), outputs, strict=True):
        row, found = compare(job, *pair)
        stats.append(row)
        seeds.extend(found)
    old = json.loads((ROOT/"results/period_three_audit.json").read_text())["rows"]
    key = lambda s: (s["base"], s["digit"], s["width"])
    require([key(s) for s in old] ==
            [key(s) for s in seeds if s["schedule"] == "001" and s["base"] <= 56181149],
            "overlap with unrestricted period-three census")
    return dict(limits=LIMITS, sources={src.name: sha256(src.read_bytes()).hexdigest()
                                        for src in ENGINES}, blocks=stats, witnesses=seeds)


def run(threads):
    with tempfile.TemporaryDirectory() as tmp:
        executables = [Path(tmp)/s.stem for s in ENGINES]
        for src, exe in zip(ENGINES, executables):
            subprocess.run(["g++", "-O3", "-std=c++20", "-Wall", "-Wextra", "-march=native",
                            src, "-o", exe], check=True)

        def execute(job):
            query = " ".join(map(str, job))+"\n"
            return tuple(subprocess.check_output([e], input=query, text=True) for e in executables)

        with ThreadPoolExecutor(max_workers=threads) as pool:
            return combine(pool.map(execute, ranges()))


def save(data):
    REPORT.write_text(json.dumps(data, separators=(",", ":"))+"\n")
    print(len(data["witnesses"]), "interpolation proofs", data["blocks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    args = parser.parse_args()
    save(run(args.threads))
