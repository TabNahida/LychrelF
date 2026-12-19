#!/usr/bin/env python3
"""Exhaust the two- and three-overflow cases up to the first period-seven hit."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SOURCES = [ROOT/"scripts"/name for name in ("period_seven_layers.cpp",
           "audit_period_seven.cpp", "period_seven_bounded.cpp")]
LIFTED = ROOT/"results/lifted_one_overflow.json"
REPORT = ROOT/"results/period_seven.json"
LAST = 331599
LARGE = {"0000101": (41709, 92604, 126014), "0001001": (), "0010101": (6805, 73540)}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def schedules():
    words = set()
    for s in product("01", repeat=7):
        word = "".join(s)
        if word.count("1") in (2, 3) and "11" not in word+word:
            rotations = [word[i:]+word[:i] for i in range(7)]
            words.add(min(rotations))
    require(words == set(LARGE), "incomplete necklaces")
    return sorted(words)


def jobs():
    for word in schedules():
        for i in range(1, LAST+1, 2000):
            end = min(LAST, i+1999)
            lo = i
            for k in LARGE[word]:
                if lo <= k <= end:
                    if lo < k:
                        yield word, lo, k-1, False
                    yield word, k, k, True
                    lo = k+1
            if lo <= end:
                yield word, lo, end, False


def check_single():
    lifted = json.loads(LIFTED.read_text())
    require(lifted["limits"]["7"] >= 16129*LAST+1, "single-overflow coverage")
    s, = [s for s in lifted["witnesses"] if s["schedule"] == "0000001"]
    require((s["base"], s["digit"], s["width"]) ==
            (16129*LAST+1, 127*LAST*10, 2355), "first single overflow")
    return s["base"]


def parse(job, line, audit=False):
    word, start, end, special = job
    if special:
        engine, text, k, bits, *values = line.split()
        require((engine, text, int(k), int(bits)) ==
                ("audit" if audit else "primary", word, start, 23) and start == end, "large case")
    else:
        text, lo, hi, *values = line.split()
        require((text, int(lo), int(hi)) == (word, start, end), "wrong block")
    a, b, r, *more = map(int, values)
    require(a >= end-start+1 and b >= r >= 0 and r <= end-start+1, "coverage counters")
    if special or audit:
        require(not more, "extra output")
    else:
        peak, where = more
        require(0 <= peak < a and (start <= where <= end if peak else where == 0), "peak")
    return [a, b, r, *more]


def combine(outputs):
    rows, totals = [], [[0]*3, [0]*3]
    count = 0
    for job, pair in zip(jobs(), outputs, strict=True):
        primary, independent = pair
        values = [parse(job, primary), parse(job, independent, True)]
        for t, v in zip(totals, values):
            for i in range(3):
                t[i] += v[i]
        rows.append([*job, *values])
        count += job[2]-job[1]+1
    require(count == 3*LAST, "range gaps")
    return dict(minimum=check_single(), cases=count, alignments=126*count,
                verdict="both searches exclude every terminal",
                sources={s.name: sha256(s.read_bytes()).hexdigest() for s in SOURCES},
                single_overflow_sha256=sha256(LIFTED.read_bytes()).hexdigest(),
                totals=totals, blocks=rows)


def run(threads):
    with tempfile.TemporaryDirectory() as tmp:
        exe = [Path(tmp)/s.stem for s in SOURCES]
        for s, f in zip(SOURCES, exe):
            subprocess.run(["g++", "-O3", "-std=c++20", "-Wall", "-Wextra", "-march=native",
                            s, "-o", f], check=True)

        def execute(job):
            w, lo, hi, special = job
            lines = []
            for i, label in enumerate(("primary", "audit")):
                query = f"{label} {w} {lo} 23" if special else f"{w} {lo} {hi}"
                target = exe[2] if special else exe[i]
                lines.append(subprocess.check_output([target], input=query+"\n", text=True))
            return lines

        with ThreadPoolExecutor(max_workers=threads) as pool:
            return combine(pool.map(execute, jobs()))


def verify(data):
    """Check saved coverage, hashes and counters without rerunning the queues."""
    def replay():
        for word, lo, hi, special, producer, reviewer in data["blocks"]:
            pair = []
            for name, numbers in zip(("primary", "audit"), (producer, reviewer)):
                header = [name, word, lo, 23] if special else [word, lo, hi]
                pair.append(" ".join(map(str, header+numbers)))
            yield pair
    require(data == combine(replay()), "changed report")


def save(data):
    verify(data)
    REPORT.write_text(json.dumps(data, indent=2)+"\n")
    print(data["cases"], data["alignments"], data["totals"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        verify(json.loads(REPORT.read_text()))
        print("coverage, counters and source bindings verified")
    else:
        save(run(args.threads))
