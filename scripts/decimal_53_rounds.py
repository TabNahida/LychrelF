"""Exact decimal returns at 53-step intervals and an arbitrary-middle family.

The CPU implementation checks every protected cut and compares each return
with the original integer. Optionally do both again on a CUDA device.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_53 as example, decimal_bounds as db, decimal_guard as guard  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_53_rounds.json"
WIDTH, BITS = example.WIDTH, example.BITS
PERIOD, ROUNDS = len(BITS), 2263
PROTECTED, LIMIT = 113736, 16384
SAMPLES = (1, 2, 100, 500, 1000, 1136, 1137, 1195, 1196, 2000, 2136, 2145, 2259, 2262, 2263)


def split_counts(seed, fixed=0):
    """Allow all ordered splits except a leading zero outside a fixed prefix."""
    counts = Counter()
    for i in range(fixed, WIDTH):
        q = int(seed[i])+int(seed[-1-i])
        choices = min(19-q, q+1)-int(not i and q <= 9)
        check(1 <= choices <= 10, "split multiplicity")
        counts[choices] += 1
    n = prod(k**v for k, v in counts.items())
    # No decimal rendering of a 16,488-digit integer is needed.
    power = n.bit_length()*30103//100000
    while 10**power > n:
        power -= 1
    check(10**power <= n < 10**(power+1), "split count")
    return dict(fixed=fixed, factors=[counts[j] for j in range(1, 11)],
                power=power, first_three=n*100//10**power)


def read_matches(rows, rounds, size):
    out = []
    for expected, line in enumerate(rows, 1):
        name, index, a, b, c = line.split()
        high, low, pairs = int(a), int(b), int(c)
        check(name == "return" and int(index) == expected and
              0 <= min(high, low) <= pairs <= size and max(high, low) <= size,
              "comparison")
        out.append((high, low, pairs))
    check(len(out) == rounds, "number of rounds")
    return out


def unpack(text, size, steps):
    growth, hits, counts, first, last = text.splitlines()
    check(growth.startswith("growth ") and hits == "hits" and
          counts.startswith("mismatch ") and first.startswith("first ") and
          last.startswith("last "), "transcript")
    bits, where, end = growth[7:], first[6:], last[5:]
    hist = list(map(int, counts.split()[1:]))
    check(len(bits) == steps and set(bits) <= {"0", "1"} and len(where) == steps+1 and
          len(end) == size+bits.count("1") and end.isdigit() and end[0] != "0" and
          hist == [where.count(guard.orbit.encode(i)) for i in range(len(hist))] and
          sum(hist) == len(where), "orbit lengths")
    return bits, where, end


def first_change(word):
    return next((i for i, c in enumerate(word) if c != word[i % PERIOD]), len(word))


def filehash(text):
    return sha256(text.encode("ascii")).hexdigest()


def read_depth(tape, final, steps, width):
    depth = [v[0] for v in guard.CUT.iter_unpack(tape)] + [final]
    check(len(depth) == steps+1 and depth[0] == width and final > 0 and
          all(a >= b for a, b in zip(depth, depth[1:])), "protected depths")
    return depth


def verify(folder, cuda):
    seed = example.DIGITS.read_text().strip()
    check(int(seed[0])+int(seed[-1]) == 7, "initial nonpalindrome")
    steps = PERIOD*ROUNDS
    matches = (seed, steps, "--matches", PERIOD)
    full = db.run("decimal_orbit", *matches)
    if cuda:
        check(full == db.run("cuda_orbit", *matches), "CUDA return mismatches")
    lines, body = full.split("growth ")
    table = read_matches(lines.splitlines(), ROUNDS, len(seed))
    check(table[0] == (WIDTH, WIDTH, WIDTH), "first return")
    plain = "growth "+body
    check(plain == db.run("decimal_orbit", seed, steps, "scalar"), "scalar replay")
    growth, mismatch, end = unpack(plain, len(seed), steps)
    check(growth[:PERIOD] == BITS and table[-1] == (1, 0, 0) and
          seed[0] == end[0] and seed[1] != end[1] and seed[-1] != end[-1],
          "terminal comparison")

    cuts, transcript = folder/"cuts.bin", folder/"orbit.txt"
    db.run("decimal_guard", "--seed", WIDTH, PROTECTED, LIMIT, source=example.DIGITS, output=cuts)
    args = (seed, PROTECTED, "--cuts", cuts)
    early = db.run("decimal_orbit", *args)
    if cuda:
        check(early == db.run("cuda_orbit", *args), "CUDA cut replay")
    gains, positions, last = unpack(early, len(seed), PROTECTED)
    check(growth.startswith(gains) and mismatch.startswith(positions), "prefix replay")
    transcript.write_text(early)
    audit = db.run("audit_decimal_guard", cuts, transcript, WIDTH, PROTECTED, LIMIT,
                   "--width", len(seed))
    t, n, fixed, tested, total = map(int, audit.split())
    check(t == PROTECTED and n == len(last), "audited time interval")
    depths = read_depth(cuts.read_bytes(), fixed, t, WIDTH)
    rows = []
    best = len(seed)
    for i, (a, b, q) in enumerate(table, 1):
        best = min(a, b, best)
        protected = depths[i*PERIOD] if i*PERIOD <= t else None
        if protected is not None:
            check(protected <= best, "periodic reference")
        if i in SAMPLES:
            rows.append(dict(round=i, high=a, low=b, sums=q, minimum=best, guaranteed=protected))
    check(first_change(growth) >= t and first_change(mismatch) > t, "53-step pattern")
    return dict(spacing=PERIOD, growth=BITS, digits=db.digest(example.DIGITS),
                rounds=ROUNDS, steps=steps, last_width=len(end), no_palindrome=True,
                first_different_gain_index=first_change(growth),
                first_different_mismatch_time=first_change(mismatch),
                returns_sha256=filehash(lines), orbit_sha256=filehash(plain),
                splits=[split_counts(seed, k) for k in (0, 10000, 11348)],
                family=dict(steps=t, limit=LIMIT, final_depth=fixed, tails=tested,
                            tail_lengths=total, cuts=db.digest(cuts), orbit_sha256=filehash(early)),
                checks=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--cuda", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = verify(Path(tmp), args.cuda)
    store(REPORT, report, args.write)
    print("Checked", ROUNDS, "rounds and verified", PROTECTED, "steps for every middle.")


if __name__ == "__main__":
    main()
