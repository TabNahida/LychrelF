"""Decimal orbit records and independent checks of the finite 196 claim.

With --long a full CPU trajectory is computed for each horizon. --cuda
also computes the entire trajectories on a CUDA device. The raw transcripts
are temporary unless --keep is used. The public reports contain fingerprints.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from pathlib import Path
import random
import string
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_bounds as db  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LENGTHS = (1_000_000, 10_000_000)
LENGTH_EXTENSION = {1_000_000: 699, 10_000_000: 701}
REPORT = ROOT / "results/decimal_orbit.json"
ALPHABET = string.ascii_uppercase+string.ascii_lowercase


def encode(j):
    return ALPHABET[j] if j < len(ALPHABET) else f"[{j}]"


def direct(seed, steps):
    """Small reference. This uses Python integers, including after a hit."""
    word, growth, hits, counts, trace = str(seed), [], [], Counter(), []
    for i in range(steps+1):
        rev = word[::-1]
        if word == rev:
            hits.append(i)
            trace.append("-")
        else:
            k = next(j for j, (x, y) in enumerate(zip(word, rev)) if x != y)
            counts[k] += 1
            trace.append(encode(k))
        if i < steps:
            new = str(int(word)+int(rev))
            growth.append(str(len(new)-len(word)))
            word = new
    return "growth " + "".join(growth) + "\n" + " ".join(map(str, ("hits", *hits))) + "\n" + (
        " ".join(map(str, ("mismatch", *(counts[j] for j in range(max(counts, default=-1)+1)))))
        + "\nfirst " + "".join(trace) + "\nlast " + word + "\n")


def controls(cuda=False):
    rng = random.Random(196)
    cases = [(str(n), 20) for n in (1, 9, 10, 99, 196, 4994, 879, 10000)]
    cases += [("1"*68+"12"+"1"*68, 11), ("1"+"0"*128+"9"*128+"8", 12)]
    for w in (15, 16, 17, 31, 32, 33, 63, 64, 65, 129, 257):
        cases += [("9"*w, 40), ("9"+"4"*w+"5"*w+"9", 35),
                  ("1"+"".join(str(rng.randrange(10)) for _ in range(w-1)), 68)]
    cases.append(("196", 10_000))
    for seed, t in cases:
        out = direct(seed, t)
        check(db.run("decimal_orbit", seed, t, "scalar") == out, "scalar arithmetic")
        check(db.run("decimal_orbit", seed, t) == out, "CPU arithmetic")
        if cuda:
            check(db.run("cuda_orbit", seed, t) == out, "GPU arithmetic")
    return len(cases)


def prefix_step(sums):
    """Return only whole digit pairs fixed for both possible inner carries.

    Sums are outside first. Trim the high stream before its first ambiguous
    digit, including the shift. The low stream is deterministic throughout.
    """
    k = len(sums)
    out = []
    carry = 0
    for q in sums:
        carry, digit = divmod(q+carry, 10)
        out.append(digit)
    fixed = k-1
    while fixed >= 0 and sums[fixed] == 9:
        fixed -= 1
    check(fixed >= 0, "no forced growth bit")
    carry = int(sums[fixed] >= 10)
    high = []
    for j in range(fixed-1, -1, -1):
        carry, digit = divmod(sums[j]+carry, 10)
        high.append(digit)
    if carry:
        high.append(1)
    high.reverse()
    return high, out[:len(high)]


def fixed_prefix(q, steps):
    """Stop when this test can no longer guarantee a mismatch."""
    depth = len(q)
    check(depth and q[0] > 0 and all(0 <= v <= 18 for v in q), "bad prefix")
    max_agreement = passed = 0
    while passed < steps:
        if all(v == 9 for v in q):
            break
        high, low = prefix_step(q)
        if high == low:
            break
        passed += 1
        k = next(j for j, (x, y) in enumerate(zip(high, low)) if x != y)
        max_agreement = max(max_agreement, k)
        q = [x+y for x, y in zip(high, low)]
    check(steps == passed, "missing a forced mismatch")
    return dict(initial_pairs=depth, steps=passed, final_pairs=len(q),
                max_agreement=max_agreement)


def prefix(word, depth):
    check(len(word) >= 2*depth, "short endpoint")
    return [int(word[i])+int(word[-i-1]) for i in range(depth)]


def continuation(word, depth=512, steps=103):
    return fixed_prefix(prefix(word, depth), steps)


def digest(text):
    return sha256(text.encode("ascii")).hexdigest()


def parse(text, t, *, seed="196"):
    """Check a palindrome-free transcript, including a segment resumed from seed."""
    check(seed.isascii() and seed.isdigit() and seed[0] != "0", "starting number")
    growth, hits, counts, trace, last = text.splitlines()
    check(hits == "hits", "unexpected palindrome or malformed hits")
    check(growth.startswith("growth ") and counts.startswith("mismatch ")
          and trace.startswith("first ") and last.startswith("last "), "missing field")
    growth, trace, last = growth[7:], trace[6:], last[5:]
    check(len(growth) == t and set(growth) <= set("01"), "growth")
    check(len(last) == len(seed)+growth.count("1") and last.isascii()
          and last.isdigit() and last[0] != "0", "last number")
    check(len(trace) == t+1 and set(trace) <= set(ALPHABET), "unexpected match or large index")
    hist = Counter(trace)
    frequencies = list(map(int, counts.split()[1:]))
    check(0 < len(frequencies) <= len(ALPHABET) and frequencies[-1] > 0
          and sum(frequencies) == t+1, "histogram size")
    check(frequencies == [hist[encode(i)] for i in range(len(frequencies))], "histogram")
    for word, code in ((seed, trace[0]), (last, trace[-1])):
        mismatch = next((j for j, (a, b) in enumerate(zip(word, reversed(word))) if a != b), None)
        check(mismatch is not None and code == encode(mismatch), "endpoints")
    return growth, trace, last, frequencies


def report(text, t, *, extension=None):
    growth, trace, word, frequencies = parse(text, t)
    high = 0
    records = []
    # Each new record is the earliest time having that many matches.
    for i, n in enumerate(frequencies):
        if not n:
            continue
        t0 = trace.index(encode(i))
        records.append((t0, i))
    best = []
    for j, k in sorted(records):
        if not best or k > high:
            best.append([j, k])
            high = k
    sums = prefix(word, 512)
    alphabet = "0123456789ABCDEFGHI"
    encoded = "".join(alphabet[i] for i in sums)
    return dict(steps=t, digits=len(word), hits=[], first_mismatch=frequencies,
                records=best, initial_digits=word[:64], final_digits=word[-64:],
                growth_sha256=digest(growth), mismatch_sha256=digest(trace),
                integer_sha256=digest(word), transcript_sha256=digest(text),
                sums=[encoded[i:i+64] for i in range(0, 512, 64)],
                continuation=fixed_prefix(sums, LENGTH_EXTENSION.get(t, 103)
                                          if extension is None else extension))


def compare(cpu, cuda=None):
    reference = direct("196", 10_000)
    a, b, _, _ = parse(reference, 10_000)
    result = []
    for t in LENGTHS:
        data = cpu(t)
        if cuda:
            check(data == cuda(t), "independent orbit checks differ")
        growth, trace, _, _ = parse(data, t)
        check(growth.startswith(a) and trace.startswith(b), "inconsistent shorter run")
        a, b = growth, trace
        result.append(report(data, t))
    return dict(seed=196, trajectories=result)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--long", action="store_true")
    p.add_argument("--cuda", action="store_true")
    p.add_argument("--keep", type=Path, help="retain new full transcripts in this directory")
    p.add_argument("--write", action="store_true", help="write the report after long verification")
    args = p.parse_args()
    print("Checked", controls(args.cuda), "literal trajectories.")
    if not args.long:
        return
    if args.keep:
        args.keep.mkdir(parents=True, exist_ok=True)

    def compute(name, t):
        out = db.run(name, 196, t)
        if args.keep:
            with (args.keep / f"{name}-{t}.txt").open("x") as f:
                f.write(out)
        return out

    result = compare(lambda t: compute("decimal_orbit", t),
                     (lambda t: compute("cuda_orbit", t)) if args.cuda else None)
    store(REPORT, result, args.write)
    print("Checked 196 through", LENGTHS[-1], "additions, followed by",
          LENGTH_EXTENSION[LENGTHS[-1]], "forced mismatches.")


if __name__ == "__main__":
    main()
