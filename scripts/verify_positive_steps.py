#!/usr/bin/env python3
"""Contrast the two first-check conventions using independent arithmetic and native scans."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import cli  # noqa: E402
from lychrelf.block_patterns import find_block_cycle  # noqa: E402
from lychrelf.patterns import find_affine_cycle  # noqa: E402
from scripts import native_scan as scan  # noqa: E402
from scripts.native import executable  # noqa: E402
from scripts.verify_power_ancestors import digits, goal, number, direct  # noqa: E402

REPORT = ROOT/"results/positive_steps.json"


def check(ok, why):
    if not ok:
        raise ValueError(why)


def inspect(b, seed, steps, first=1):
    """Plain unbounded integers and the reversed canonical digit list, no symbolic rules."""
    n = seed
    for t in range(steps+1):
        ds = digits(b, n) or [0]
        hit = t >= first and ds == ds[::-1]
        if hit or t == steps:
            return t, len(ds), hit, n
        n += number(b, ds[::-1])


def minima(folder):
    bases = []
    for base, bound, steps in ((2, 22, 5), (4, 255, 16)):
        entry = {"base": base, "start": 1, "stop_exclusive": bound, "sharp_bound": steps}
        for first in (0, 1):
            data = scan.run_scan(1, bound, base, steps, workers=2, bin_dir=folder, from_step=first)
            histogram = Counter()
            latest = []
            for n in range(1, bound):
                t, _, hit, _ = inspect(base, n, steps, first)
                check(hit, "missing hit below proven minimum")
                histogram[t] += 1
                if t == steps:
                    latest.append(n)
            check(histogram == data["palindrome_step_histogram"] and
                  data["counts"] == {scan.PAL: bound-1}, "histogram mismatch")
            entry["from_step_"+str(first)] = dict(histogram)
            if first:
                check(latest and latest[0] == (20 if base == 2 else 199), "sharp bound")
                entry["latest_positive"] = latest
        bases.append(entry)
    gap = scan.run_scan(256, 318, 4, 17, workers=2, bin_dir=folder, from_step=1)
    survivors = [n for n in range(256, 318) if not inspect(4, n, 17)[2]]
    check(survivors == [r["seed_decimal"] for r in gap["unresolved"]] == [290], "gap in base 4")
    return bases


def repdigits(folder):
    jobs, cases = [], []
    for m in (*range(1, 13), 16, 31, 63):
        b = 1 << m
        for length in range(1, 17 if m <= 16 else 9):
            n = b**length-1
            stop = (2 if b == 2 or length == 1 else
                    m+3 if length <= 3 else 3+(m+1)*(length-3))
            cases.append((m, length, stop))
            jobs.extend(scan.Job(b, n, n+1, stop, 0, from_step=first) for first in (0, 1))
    results = iter(scan.schedule(jobs, bin_dir=folder))
    observed = Counter()
    for m, length, stop in cases:
        b = 1 << m
        n = b**length-1
        _, strict = next(results)
        _, positive = next(results)
        check(strict["steps_completed"] == 0 and strict["status"] == scan.PAL, "maximal input")
        t, width, hit, final = inspect(b, n, stop)
        check((positive["steps_completed"], positive["final_length"], positive["status"]) ==
              (t, width, scan.PAL if hit else scan.OPEN), "repdigit scan")
        check(t == stop and hit == (b == 2 or length < 4), "repdigit classification")
        if not hit:
            meeting = 2+2*(m+1)*(length-3)
            _, _, pal, other = inspect(b, b**4+b**3-2, meeting, 0)
            check(not pal and final == other, "repdigit merge")
        observed["first_positive_hit" if hit else "merged_without_hit"] += 1
    return dict(exponents=sorted({m for m, _, _ in cases}), cases=len(cases),
                outcomes=dict(observed), largest_seed_digits=max(x[1] for x in cases))


def entrances(folder):
    decimal = direct(10)
    check(len(decimal) == 921, "decimal cardinality")
    odd = {}
    for b in (*range(3, 130, 2), (1 << 63)-1, (1 << 64)-1):
        d = b//2
        n = number(b, [d, d, d, 0, 0])
        check(inspect(b, n, 1) == (1, 5, True, number(b, [d, d, 2*d, d, d])), "odd hit")
        x = n
        for _ in range(3):
            x += number(b, digits(b, x)[::-1])
        check(x == goal(b), "odd entrance")
        odd[b] = n
    jobs = [scan.Job(10, n, n+1, 13, 0, from_step=1) for n in decimal]
    jobs.extend(scan.Job(b, n, n+1, 3, 0, from_step=1) for b, n in odd.items())
    histogram = Counter()
    for job, (_, row) in zip(jobs, scan.schedule(jobs, bin_dir=folder), strict=True):
        b, n = job.base, job.start
        t, length, hit, x = inspect(b, n, job.steps)
        check(hit and row["status"] == scan.PAL and row["steps_completed"] == t and
              row["final_length"] == length, "ancestor hit")
        if b == 10:
            check(t == decimal[n]+10 and x == 4964444694, "decimal time")
            histogram[t] += 1
    check(decimal[27972] == 3 and inspect(10, 27972, 13, 0)[0] == 0, "palindromic input")
    return dict(decimal_first_hit=dict(histogram), decimal_members=len(decimal),
                odd_obstructions=len(odd), largest_odd_base=max(odd))


def suffixes(folder):
    jobs = []
    examples = [(2, 22), (3, 13), (4, 255), (4, 290), (4, 318), (8, 4095),
                (10, 0), (10, 196), (10, 27972), (16, 16**5-1), (2**64-1, 2**127)]
    for b, n in examples:
        for width in (1, 3):
            for limit, end in ((0, 0), (1, 1), (40, 0), (55, 31), (90, 90), (151, 135)):
                jobs.append(scan.Job(b, n, n+1, limit, end, 12, 4, 40, width, width > 1, 1))
    found = Counter()
    for job, (_, row) in zip(jobs, scan.schedule(jobs, bin_dir=folder), strict=True):
        b, n = job.base, job.start
        t, length, hit, _ = inspect(b, n, job.steps)
        check((t, length, hit) == (row["steps_completed"], row["final_length"],
                                   row["status"] == scan.PAL), "positive-step trajectory")
        found[row["status"]] += 1
        if hit or not job.inspect:
            check("certificate" not in row, "unexpected certificate")
            continue
        x = n + number(b, digits(b, n)[::-1])
        check(row["pattern_seed_decimal"] == x and row["pattern_origin_step"] == 1, "time origin")
        states = cli.trajectory(x, b, job.inspect-1)
        fit = find_block_cycle if job.blocks else find_affine_cycle
        args = (job.width,) if job.blocks else ()
        expected = fit(states, job.periods, job.cycles, job.latest, *args)
        check(expected == row["pattern"], "suffix fit")
        if row["status"] in (scan.BLOCK, scan.AFFINE):
            cert = row["certificate"]
            check(cert["seed_decimal"] == x and cert["entry_step"] == expected["start_step"]
                  and cert["seed_prefix_verified"], "certificate bound to wrong seed")
        if (b, n, job.inspect) == (4, 255, 90):
            check(row["status"] == (scan.BLOCK if job.blocks else scan.AFFINE), "255 proof")
    return dict(jobs=len(jobs), statuses=dict(found))


# Four base-4 digits per octet. Byte order takes care of reversing the blocks.
REVERSE4 = bytes(sum(((x >> (2*i)) & 3) << (6-2*i) for i in range(4)) for x in range(256))


def reverse4(n):
    digits4 = (n.bit_length()+1)//2
    size = (digits4+3)//4
    blocks = n.to_bytes(size, "little").translate(REVERSE4)
    return int.from_bytes(blocks, "big") >> (2*(4*size-digits4))


def finite_gap(folder):
    steps = 100_000
    job = scan.Job(4, 290, 291, steps, 4096, 64, 5, 4000, 1, False, 1)
    _, row = scan.schedule([job], bin_dir=folder)[0]
    check(row["status"] == scan.OPEN and row["pattern"] is None, "review new 290 evidence")
    x = 290
    rev = reverse4(x)
    for _ in range(steps):
        x += rev
        rev = reverse4(x)
        check(x != rev, "base-4 palindrome")
    width = (x.bit_length()+1)//2
    check(row["steps_completed"] == steps and width == row["final_length"], "290 width")
    return dict(base=4, seed=290, steps=steps, digits=width, status=scan.OPEN,
                final_integer_be_sha256=sha256(x.to_bytes((x.bit_length()+7)//8, "big")).hexdigest(),
                fit_through=job.inspect, period_limit=job.periods, start_limit=job.latest,
                minimum_cycles=job.cycles)


def run(bin_dir=None):
    with executable("native_scan", bin_dir=bin_dir, gmp=True, openmp=True) as exe:
        folder = exe.parent
        result = dict(minima=minima(folder), repdigits=repdigits(folder), entrances=entrances(folder),
                      patterns=suffixes(folder), finite_290=finite_gap(folder))
    names = ("scripts/verify_positive_steps.py", "scripts/native_scan.py", "scripts/native_scan.cpp",
             "scripts/native.py", "scripts/verify_power_ancestors.py", "lychrelf/proofs.py",
             "lychrelf/patterns.py", "lychrelf/block_patterns.py", "lychrelf/cli.py",
             "lychrelf/__init__.py", "lychrelf/core.py", "lychrelf/blocks.py",
             "lychrelf/certificates.py", "lychrelf/examples.py")
    result["inputs"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    result = run(args.bin_dir)
    raw = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(REPORT.read_text() == raw, "positive-step report differs")
    print("Checked both conventions,", result["repdigits"]["cases"], "repdigits and",
          result["patterns"]["jobs"], "suffix controls")


if __name__ == "__main__":
    main()
