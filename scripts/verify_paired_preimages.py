#!/usr/bin/env python3
"""Check weighted carry graphs for ordinary starting integers in nine bases."""

import argparse
from itertools import product
import json
from math import prod
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts import quinary  # noqa: E402
from lychrelf.powers import power_of_two_family  # noqa: E402
from scripts.verify_paired_periods import PRIMARY, check, digest, read, verify_example  # noqa: E402

SOURCE = ROOT / "scripts/paired_preimages.cpp"
REPORT = ROOT / "results/paired_preimages.json"
DIGITS = "0123456789ABCDEF"
# base, primitive overflow and carry labels, initial phase index,
# number of steps to neutral sums, lower factor in thousandths
SMALL = ((3, "00111", "11010", 0, 2, 5414),
         (6, "01", "10", 1, 2, 8196))
JOBS = ((2, "10", "10", 0, 16, 3560),
        (3, "00111", "11010", 4, 13, 6440),
        (4, "001", "001", 2, 12, 9090),
        (5, quinary.BITS, quinary.CASES[0][1], 18, 13, 13300),
        (6, "01", "10", 1, 12, 13860),
        (8, "0001", "0001", 3, 12, 23100),
        (9, "00011", "00001", 2, 11, 27370),
        (11, "001", "011", 0, 8, 26480),
        (16, "00001", "00001", 4, 10, 54230))


def extend(s, i, m):
    return "".join(s[j % len(s)] for j in range(i, i+m))


def job_text(job):
    b, bits, carries, start, length, goal = job
    return f"{b} {extend(bits, start, length)} {extend(carries, start, length)} {goal}"


def step(b, word):
    value = int(word, b)+int(word[::-1], b)
    buf = []
    while value:
        value, d = divmod(value, b)
        buf.append(DIGITS[d])
    return "".join(reversed(buf))


def samples_for(data, b, bits, carries, odd):
    if b == 2:
        check(bits == carries == "10", "binary labels")
        rows = []
        # Start at H_2 or Q_{2,1}. Wrapping once adds one neutral pair.
        for i in range(4):
            cycle, phase = divmod(1+2*odd+i, 4)
            word = power_of_two_family(2, 2+cycle)[phase][::-1]
            text = "".join(map(str, word))
            rows.append((text[:2], i%2, text[2:-2], text[-2:]))
        return 4, rows
    if b == 5:
        task, word = list(quinary.inputs())[odd]
        check((bits, carries, odd) == task[1:4], "quinary orientation")
        quinary.paired.certify(task, word)
        w = task[4]
        rows = []
        for v, a in quinary.paired.phases(task, word):
            text = "".join(map(str, v))
            rows.append((text[:w], a, text[w:-w], text[-w:]))
        return len(rows), rows
    r = next(h for row in data["rows"] if row["base"] == b for h in row["neutral"]
             if h["bits"] == extend(bits, 0, row["period"])
             and h["carries"] == extend(carries, 0, row["period"])
             and "example" in h["centers"][0])
    p = verify_example(b, r, r["centers"][odd])
    return p, r["centers"][odd]["example"]["phases"]


def frames(data, job, odd=0):
    """Recheck the infinite baseline, the mismatch and the boundary at k=0."""
    b, bits, carries, start, m, _ = job
    p, samples = samples_for(data, b, bits, carries, odd)
    check(all(x != y[::-1] for x, a, middle, y in samples), "missing fixed mismatch")
    check(start < p and p % len(bits) == p % len(carries) == 0, "periodic extension")
    out = []
    for i in range(start, start+m+2):
        x, a, middle, y = samples[i % p]
        j = (i//p)*(extend(bits, 0, p).count("1")//2)
        core = DIGITS[a]*j + middle + DIGITS[b-1-a]*j
        c, delta = int(carries[i % len(carries)]), int(bits[i % len(bits)])
        out.append((x, core, y, b**delta*c-1, c))
    for (x, core, y, alpha, beta), (X, next_core, Y, _, _) in zip(out, out[1:]):
        check(step(b, x+core+y) == X+next_core+Y, "bad ordinary step")
        check(int(core, b)+int(core[::-1], b)+alpha*b**len(core)+beta == int(next_core, b),
              "bad neutral boundary")
    return p, out


def literal_count(b, rows, k, *, images=False):
    """Exhaust all sum labels by actual whole-integer additions.

    A single realization suffices per sum list. The unchanged shell
    excludes palindromes for every ordered split.
    """
    x, middle, y, _, _ = rows[0]
    total = 0
    for sums in product(range(2*b-1), repeat=k):
        left = "".join(DIGITS[min(b-1, q)] for q in sums)
        right = "".join(DIGITS[max(0, q+1-b)] for q in reversed(sums))
        w = x+left+middle+right+y
        for i, (hi, core, lo, alpha, beta) in enumerate(rows[:-2]):
            t = step(b, w)
            H, M, L, _, _ = rows[i+1]
            inner = t[len(H)+k : -len(L)-k]
            if len(t) != len(H+M+L)+2*k or not t.startswith(H) or not t.endswith(L) or inner != M:
                break
            v, z = w[len(hi):-len(lo)], t[len(H):-len(L)]
            if int(v, b)+int(v[::-1], b)+alpha*b**len(v)+beta != int(z, b):
                break
            w = t
        else:
            d = len(x)
            if any(int(w[d+i], b)+int(w[-d-i-1], b) != b-1 for i in range(k)):
                continue
            H, M, L, alpha, beta = rows[-2]
            high = (b-1)*beta
            X, N, Y, _, _ = rows[-1]
            check(step(b, w) == X+DIGITS[high]*k+N+DIGITS[b-1-high]*k+Y,
                  "failure to join")
            total += 1 if images else prod(b-abs(b-1-q) for q in sums)
    return total


def verify(data, job, line):
    fields = line.split()
    check(len(fields) == 15 and " ".join(fields[:4]) == job_text(job), "wrong job")
    n, e, weight, iterations, support, root, least, *short = map(int, fields[4:])
    b, bits, c, start, m, goal = job
    check(n >= support > 0 and e >= n and least >= goal, "bad graph summary")
    p, rows = frames(data, job)
    p2, second = frames(data, job, 1)
    widths = [sum(map(len, r[0][:3])) for r in (rows, second)]
    check(p == p2 and sum(widths) % 2 == 1, "parity coverage")
    last = 4 if b <= 6 else 3
    for sample in (rows, second):
        controls = [literal_count(b, sample, k) for k in range(1, last+1)]
        check(controls == short[:last], f"short controls {controls} != {short} at base {b}")
    return dict(base=b, period=p, start=start, steps_to_neutral=m, bits=fields[1],
                carries=fields[2], factor_thousandths=goal, vertices=n, edges=e,
                largest_row_sum=weight, iterations=iterations, support=support,
                root_coordinate=root, floor_minimum_thousandths=least,
                base_lengths=widths, short_returns=short, literal_lengths_through=last,
                tested_sum_lists=2*sum((2*b-1)**j for j in range(1, last+1)))


def run(jobs=SMALL+JOBS, bin_dir=None):
    data = read()
    with executable(SOURCE.stem, bin_dir=bin_dir) as exe:
        rows = []
        for job in jobs:
            line = subprocess.check_output([exe], input=job_text(job)+"\n", text=True)
            row = verify(data, job, line)
            print("Verified", line.strip(), flush=True)
            rows.append(row)
    return {"source_sha256": digest(SOURCE), "primary_sha256": digest(PRIMARY),
            "quinary_sha256": digest(quinary.DIGITS),
            "verifier_sha256": digest(Path(__file__)), "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument('--bin-dir', type=Path)
    args = parser.parse_args()
    report = json.dumps(run(bin_dir=args.bin_dir), indent=2)+"\n"
    if args.write:
        REPORT.write_text(report)
    check(REPORT.read_text() == report, "preimage report differs")
