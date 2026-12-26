"""Rebuild the supplement independently of the 209-base archive.

C++ searches. Python checks ordinary integer addition, fixed-width insertion
and the phase table, then optionally generates and replays a Lean batch.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results/return_seeds.json"
LEAN = ROOT / "results/return_lean.json"
# The first entry per base is the statement exported to both kernels.
TARGETS = (
    (426, "01010101", 85),
    (802, "00010001", 534),
    (802, "00010001", 267),
    (2313, "00010001", 408),
    (21387, "00010001", 17612),
    (95660, "00010001", 78778),
    (15718074, "000000001", 6736317),
    (134216195, "000000001", 133690886),
)


def check(test, reason):
    if not test:
        raise ValueError(reason)


def store(path: Path, data, write: bool):
    text = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    if write:
        path.write_text(text)
    else:
        check(path.read_text() == text, "report changed: " + path.name)


def chunks(digits):
    return [",".join(map(str, digits[i:i+24])) for i in range(0, len(digits), 24)]


def read_chunks(blocks):
    return tuple(int(x) for line in blocks for x in line.split(","))


def fingerprint(digits):
    return sha256(",".join(map(str, digits)).encode()).hexdigest()


def value(base: int, word: tuple[int, ...]) -> int:
    """An integer evaluator with logarithmic recursion depth for long words."""
    if len(word) <= 32:
        result = 0
        for d in word:
            result = result*base+d
        return result
    m = len(word)//2
    return value(base, word[:-m])*base**m+value(base, word[-m:])


def step(b, word):
    out = []
    carry = 0
    for l, r in zip(word, reversed(word)):
        carry, digit = divmod(l+r+carry, b)
        out.append(digit)
    if carry:
        out.append(carry)
    return tuple(reversed(out))


def insert(seed, w, d, k):
    return seed[:w]+(d,)*k+seed[w:]


def certify(b: int, schedule: str, d: int, seed: tuple[int, ...]):
    """At each phase both sides are affine in b**k. Check k=0 and k=1."""
    w = len(seed)//2
    check(b >= 3 and w and len(seed) == 2*w and seed[0] and
          all(0 <= digit < b for digit in seed), "digit range or width")
    check(0 < d < b-1 and schedule and set(schedule) <= {"0", "1"} and
          "1" in schedule, "middle or schedule")
    y, digit, growth = seed, d, 0
    phases, mismatch = [], []
    for bit in schedule:
        check(len(y) == 2*w+growth and y[w:w+growth] == (digit,)*growth, "phase shape")
        diff = next((j for j in range(w) if y[j] != y[-1-j]), None)
        check(diff is not None, "missing fixed mismatch")
        mismatch.append(diff)
        phases.append((y, digit))
        z, e = step(b, y), (2*digit) % (b-1)
        growth += int(bit)
        check(len(z) == 2*w+growth, "overflow")
        for k in (0, 1):
            xk = insert(y, w, digit, k)
            zk = insert(z, w, e, k)
            check(value(b, xk)+value(b, xk[::-1]) == value(b, zk), "integer identity")
        y, digit = z, e
    check(digit == d and y == insert(seed, w, d, growth), "return")
    row = dict(base=b, period=len(schedule), growth=growth, schedule=schedule,
               inserted_digit=d, length=len(seed), seed_sha256=fingerprint(seed),
               mismatch=mismatch, digits=chunks(seed))
    return row, phases


def checks(entries):
    """Cross-check phase separation on the actual finite words."""
    tables, rows = {}, []
    check(len(entries) == len(TARGETS), "number of seeds")
    for (b, schedule, d), seed in zip(TARGETS, entries):
        row, phases = certify(b, schedule, d, seed)
        rows.append(row)
        tables[b, d] = phases
    # In 426 the phase six variant, with its run removed, returns to
    # parameter one of the displayed seed in two steps.
    first = tables[426, 85]
    y, d = first[6]
    cut = len(first[0][0])//2
    rotated = y[:cut]+y[-cut:]
    check(d == 340, "rotation digit")
    _, rotated_phases = certify(426, "01010101", d, rotated)
    for k in (0, 1):
        check(step(426, step(426, insert(rotated, cut, d, k))) ==
              insert(first[0][0], cut, 85, k+1), "rotation")
    # A shift must preserve the cyclic length increments and align
    # the two middle digits. Break every residual shift by a fixed pair.
    shifts = []
    for b, pattern, d in TARGETS:
        table = tables[b, d]
        w = len(table[0][0])//2
        for i, (x, e) in enumerate(table[1:], 1):
            if d != e or pattern != pattern[i:]+pattern[:i]:
                continue
            pos = next((r for r in range(w) if table[0][0][r] != x[r] or
                        table[0][0][-1-r] != x[-1-r]), None)
            check(pos is not None, "undistinguished phase")
            shifts.append([b, d, i, pos])
    check(all(tables[802, 267][i][1] != 534 for i in (0, 4)), "two 802 families")
    return dict(entries=rows, fixed_shift_mismatches=shifts,
                rotated_426=dict(digit=340, seed_sha256=fingerprint(rotated),
                                 length=len(rotated), phase_count=len(rotated_phases)))


def command(binary, request, mode="interval", digit=None, threads=1):
    args = [str(binary), mode]
    if digit is not None:
        args.append(str(digit))
    env = dict(os.environ, OMP_NUM_THREADS=str(threads))
    proc = subprocess.run(args, input=request, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, check=False)
    check(proc.returncode == 0, f"search error {proc.returncode}: {proc.stderr[:500]}")
    return proc.stdout.splitlines()


def find(binary, target):
    b, schedule, d = target
    if b == 21387:
        rows = subprocess.check_output(
            [binary.with_name("return_orbits"), str(b), schedule, "99000000", "in", "packed"],
            text=True).splitlines()
    else:
        rows = command(binary, f"{schedule} {b} {b} 1 0 60000000\n", digit=d)
    check(len(rows) == 2 and rows[-1].startswith("R ") and rows[0].startswith("H "), "no seed")
    a, e, width, *digits = map(int, rows[0].split()[1:])
    check((a, e, 2*width) == (b, d, len(digits)), "seed protocol")
    return tuple(digits)


def formal(data, folder, name="ReturnSeeds"):
    sys.path.insert(0, str(ROOT))
    from scripts import catalogue_terms, verify_catalogue_export as replay
    primary = {}
    for row in data["entries"]:
        primary.setdefault(row["base"], row)
    pairs = [(dict(row, proof="one_run", entry=0), read_chunks(row["digits"]))
             for row in primary.values()]
    folder.mkdir(parents=True, exist_ok=True)
    kernels = replay.Kernels(folder)
    kernels.common()
    source = catalogue_terms.source(pairs)
    check(source == (ROOT/"formal"/(name+".lean")).read_text(), "generated Lean source changed")
    (folder / (name+".lean")).write_text(source)
    kernels.export(name, list(primary))
    report = replay.replay(kernels, name, list(primary.values()))
    report["inputs"] = {
        "formal/"+m+".lean": replay.digest(ROOT / "formal" / (m+".lean")) for m in replay.MODULES
    }
    report["seeds"] = {str(b): row["seed_sha256"] for b, row in primary.items()}
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="regenerate the displayed starting words")
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--lean", action="store_true", help="build proofs and replay both kernels")
    ap.add_argument("--keep", type=Path, help="retain generated Lean source and export here")
    ap.add_argument("--write", action="store_true", help="update regenerated reports")
    ap.add_argument("--base", type=int, help="print seed digits, high first")
    args = ap.parse_args()
    if args.keep and not args.lean:
        ap.error("--keep needs --lean")
    if args.write and not (args.search or args.lean):
        ap.error("--write needs --search or --lean")
    if args.search:
        with ThreadPoolExecutor(args.jobs) as pool:
            entries = list(pool.map(lambda t: find(args.bin_dir / "return_search", t), TARGETS))
    else:
        entries = [read_chunks(row["digits"]) for row in json.loads(REPORT.read_bytes())["entries"]]
    data = checks(entries)
    store(REPORT, data, args.search and args.write)
    if args.base:
        found = [row for row in data["entries"] if row["base"] == args.base]
        check(found, "base outside this supplement")
        for row in found:
            print(",".join(row["digits"]))
    else:
        print("Checked", len(entries), "seeds in", len({t[0] for t in TARGETS}), "bases")
    if args.lean:
        with TemporaryDirectory() as tmp:
            record = formal(data, args.keep or Path(tmp))
        store(LEAN, record, args.write)


if __name__ == "__main__":
    main()
