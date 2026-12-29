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
from scripts import decimal_53_long as large, decimal_53_record as latest  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_53_rounds.json"
WIDTH, BITS = example.WIDTH, example.BITS
PERIOD, ROUNDS = len(BITS), 2263
PROTECTED, LIMIT = 113736, 16384
SAMPLES = (1, 2, 100, 500, 1000, 1136, 1137, 1195, 1196, 2000, 2136, 2145, 2259, 2262, 2263)


def split_counts(seed, fixed=0, width=WIDTH):
    """Allow all ordered splits except a leading zero outside a fixed prefix."""
    counts = Counter()
    check(0 <= fixed <= width <= len(seed)//2, "invalid split range")
    for i in range(fixed, width):
        q = int(seed[i])+int(seed[-1-i])
        choices = min(19-q, q+1)-int(not i and q <= 9)
        check(1 <= choices <= 10, "split multiplicity")
        counts[choices] += 1
    n = prod(k**v for k, v in counts.items())
    # Avoid rendering tens of thousands of digits just to extract an exponent.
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


LONG_REPORT = ROOT/"results/decimal_53_long_rounds.json"
LONG_SAMPLES = (1, 2, 3, 5, 6, 1000, 2000, 2500, 2933, 2934, 3000, 3069, 3070, 4000, 4067,
                4068, 4255, 4256, 5000, 5076, 5077, 5312, 5313, 5314, 6000)


RECORD_REPORT = ROOT/"results/decimal_53_record_rounds.json"
RECORD_SAMPLES = (1, 2, 3, 514, 515, 537, 538, 1000, 1533, 1534, 1602, 1603, 2000, 3000, 3442,
                  3443, 3599, 3600, 4000, 4576, 4577, 4785, 4786, 5000, 5484, 5485, 5585, 5586,
                  5740, 5741, 5842, 5843, 5844, 5845, 6000, 7000)


def verify(folder, cuda, long=False, record=False):
    check(not (long and record), "choose one reference")
    failed = (1, 0, 0)
    if record:
        witness = latest.WITNESS
        rounds, protected, samples = 7000, 296022, RECORD_SAMPLES
        first, failure, splits = (55143, 55143, 55143), 5844, (0, 10000, 21145, 40000, 50000)
        failed = (0, 0, 1)
    elif long:
        witness = large.WITNESS
        rounds, protected, samples = 6000, 269054, LONG_SAMPLES
        first, failure, splits = (50036, 50037, 50036), 5314, (0, 10000, 21145, 40000)
    else:
        witness = example.WITNESS
        rounds, protected, samples = ROUNDS, PROTECTED, SAMPLES
        first, failure, splits = (WIDTH, WIDTH, WIDTH), ROUNDS, (0, 10000, 11348)
    seed = witness.digits.read_text().strip()
    width = witness.width
    check(len(seed) == witness.length and
          any((int(seed[i])+int(seed[-1-i])) % 2 for i in range(width)), "odd sum")
    steps = PERIOD*rounds

    def replay(*options):
        out = db.run("decimal_orbit", "-", *options, source=witness.digits)
        if cuda:
            check(out == db.run("cuda_orbit", "-", *options, source=witness.digits),
                  "CUDA orbit mismatch")
        return out

    full = replay(steps, "--matches", PERIOD)
    lines, body = full.split("growth ")
    table = read_matches(lines.splitlines(), rounds, len(seed))
    check(table[0] == first and table[failure-1] == failed and
          all(a and b and q for a, b, q in table[:failure-1]), "first or failed return")
    plain = "growth "+body
    check(plain == db.run("decimal_orbit", "-", steps, "scalar", source=witness.digits),
          "scalar replay")
    growth, mismatch, end = unpack(plain, len(seed), steps)
    check(growth[:PERIOD] == witness.pattern, "growth pattern")

    cuts, transcript = folder/"cuts.bin", folder/"orbit.txt"
    db.run("decimal_guard", "--seed", width, protected, LIMIT, source=witness.digits, output=cuts)
    early = replay(protected, "--cuts", cuts)
    gains, positions, last = unpack(early, len(seed), protected)
    check(growth.startswith(gains) and mismatch.startswith(positions), "prefix replay")
    transcript.write_text(early)
    audit = db.run("audit_decimal_guard", cuts, transcript, width, protected, LIMIT,
                   "--width", len(seed))
    t, n, fixed, tested, total = map(int, audit.split())
    check(t == protected and n == len(last), "audited time interval")
    depths = read_depth(cuts.read_bytes(), fixed, t, width)
    rows = []
    best = len(seed)
    for i, (a, b, q) in enumerate(table, 1):
        best = min(a, b, best)
        guaranteed = depths[i*PERIOD] if i*PERIOD <= t else None
        if guaranteed is not None:
            check(guaranteed <= best, "periodic reference")
        if i in samples:
            rows.append(dict(round=i, high=a, low=b, sums=q, minimum=best, guaranteed=guaranteed))
    check(first_change(growth) >= t and first_change(mismatch) > t, "53-step pattern")
    return dict(spacing=PERIOD, growth=witness.pattern, digits=db.digest(witness.digits),
                rounds=rounds, steps=steps, last_width=len(end), no_palindrome=True,
                first_different_gain_index=first_change(growth),
                first_different_mismatch_time=first_change(mismatch),
                returns_sha256=filehash(lines), orbit_sha256=filehash(plain),
                splits=[split_counts(seed, k, width) for k in splits],
                family=dict(steps=t, limit=LIMIT, final_depth=fixed, tails=tested,
                            tail_lengths=total, cuts=db.digest(cuts), orbit_sha256=filehash(early)),
                checks=rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--cuda", action="store_true")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--record", action="store_true", help="use the 110,299-digit example")
    group.add_argument("--long", action="store_true", help="use the 100,078-digit example")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        report = verify(Path(tmp), args.cuda, args.long, args.record)
    path = RECORD_REPORT if args.record else LONG_REPORT if args.long else REPORT
    store(path, report, args.write)
    print("Checked", report["rounds"], "rounds and verified", report["family"]["steps"],
          "steps for every middle.")


if __name__ == "__main__":
    main()
