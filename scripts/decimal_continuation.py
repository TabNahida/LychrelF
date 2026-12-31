"""Extend the protected boundary at 120 million steps, then branch on both carries.

The last part is a separate statement for any decimal integer with the
indicated outer sums. The first allowed alignment is a stopping condition,
not a claim of a palindrome.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import groupby
import json
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_chain as c  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

db = c.db
REPORT = ROOT/"results/decimal_continuation.json"
ARCHIVE = ROOT/"results/decimal_continuation.xz"
ENGINE = db.ENGINE/"decimal_tail"
LENGTH, LIMIT, BUDGET = 461000, 579, 262144
DIGITS = "0123456789ABCDEFGHI"


def encode(q):
    return "".join(DIGITS[x] for x in q)


def start(record, saved=None):
    word = lzma.decompress(ARCHIVE.read_bytes()).decode("ascii")
    check(word.isdigit() and len(word) == 2*record["remaining"]
          and record["final_ends_sha256"] == c.orbit.digest(word), "120M boundary")
    if saved is not None:
        last = c.Leg(saved, c.LEGS, c.STEPS, c.CAP)
        check(word == c.boundary(last, record["remaining"])
              and db.digest(last.transcript)["sha256"] == record["segments"][-1][-1],
              "segment 200")
    return word


def ranges(states, key, lo, hi):
    prev = states.get(key)
    states[key] = (lo, hi) if prev is None else (min(lo, prev[0]), max(hi, prev[1]))


def streams(states, width):
    """Use ordinary decimal integers. The two high sums differ by one.
    The low integer is added in the opposite order, keeping its last digits.
    """
    left = bytes(48+min(v, 9) for v in range(19))+bytes(237)
    right = bytes(48+max(0, v-9) for v in range(19))+bytes(237)
    correction = int.from_bytes(b'0'*width, "big")*2
    largest = 10**width
    for a, (lo, hi) in states.items():
        x, y = a.translate(left), a.translate(right)
        high = int(x)+int(y)
        low = int(x[::-1])+int(y[::-1])
        bottom = str(low % largest).zfill(width).encode()[::-1]
        offset = int.from_bytes(bottom, "big")-correction
        for value in (high, high+1):
            top = str(value).encode()[:width]
            # No cross-byte carries. The top digits are at least ASCII '0'.
            sums = (offset+int.from_bytes(top, "big")).to_bytes(width, "big")
            g = value >= largest
            yield sums, g, top == bottom, lo+g, hi+g


def replay(seed, cap, steps):
    states = {seed: (0, 0)}
    width = len(seed)
    rows = []
    for _ in range(steps):
        found, gains, equal = {}, 0, 0
        for q, g, h, low, high in streams(states, width):
            ranges(found, q, low, high)
            gains += g
            equal += h
        while len(found) > cap:
            width -= 1
            check(width, "no positive length fits")
            old, found = found, {}
            for q, (low, high) in old.items():
                ranges(found, q[:width], low, high)
        rows.append([width, len(states), len(found), gains, equal])
        if equal:
            break
        states = found
    return rows, states


def native(seed, cap, steps):
    out = subprocess.check_output([ENGINE, str(cap), str(steps)], input=encode(seed)+"\n", text=True)
    head, tail = out.split("prefixes\n")
    rows, states = [], {}
    for i, line in enumerate(head.splitlines(), 1):
        j, *row = map(int, line.split())
        check(i == j and len(row) == 5, "step row")
        rows.append(row)
    for line in tail.splitlines():
        q, lo, hi = line.split()
        key = bytes(DIGITS.index(x) for x in q)
        check(key not in states, "duplicate tail")
        states[key] = int(lo), int(hi)
    return rows, states


def terminal_digest(states):
    return c.orbit.digest("".join(f"{encode(x)} {a} {b}\n" for x, (a, b) in sorted(states.items())))


def density_prices(data, words):
    """Lookup a sorted set of prefixes in one traversal of the density tree.

    A leaf bounds every member of the group. At an incomplete branch keep
    the worst leaf over that subtree instead of extending a word by zeros.
    """
    def after(i, count):
        while count:
            end = i+count
            check(end <= len(data), "overlong subtree")
            count = 19*data.count(b"\xff", i, end)
            i = end
        return i

    def visit(i, subset, depth):
        if data[i] != 255:
            return data[i]
        if depth == len(subset[0]):
            j = after(i+1, 19)
            return max(t for t in data[i+1:j] if t != 255)
        i += 1
        first = int(depth == 0)
        best = 0
        for digit, members in groupby(subset, key=lambda q: q[depth]):
            check(first <= digit < 19, "missing branch")
            i = after(i, digit-first)
            best = max(best, visit(i, list(members), depth+1))
            first = digit
        return best

    check(words and all(len(q) == len(words[0]) > 0 for q in words), "prefix sizes")
    return visit(0, sorted(words), 0)


def prices(states):
    data = lzma.decompress(c.trade.proof.CODES.read_bytes())
    check(sha256(data).hexdigest() == json.loads(c.trade.REPORT.read_text())["sha256"],
          "joint tree")
    tree = c.trade.Tree(data)
    score = max(2*hi+tree.lookup(q) for q, (_, hi) in states.items())
    known = json.loads((db.RESULT/"density.json").read_text())
    check(db.digest(db.XZ) == known["archive"], "density archive")
    with TemporaryDirectory() as folder:
        raw, path = Path(folder)/"packed", Path(folder)/"tree"
        db.expand(db.XZ, raw)
        db.reduce_tree("unpack", 11, raw, path)
        check(db.digest(path) == {k: known[k] for k in ("sha256", "bytes")}, "density tree")
        charge = density_prices(path.read_bytes(), list(states))
    return dict(joint_with_twice_gains=score, frequency=charge)

def summarize(record, segment, growth, mismatch, seed, rows, states):
    check(segment[:2] == [record["remaining"], len(seed)] and len(growth) == LENGTH
          and len(mismatch) == LENGTH+1 and mismatch.isalpha(), "reference leg")
    check(seed[:2] == b"\x0c\x11", "expected an odd second sum")
    check(len(rows) == LIMIT and all(not r[4] for r in rows[:-1]) and rows[-1][4] > 0,
          "wrong stopping time")
    check(len(states) == rows[-1][1] and all(len(x) == rows[-2][0] for x in states),
          "last protected frontier")
    fixed = next(i for i, (_, size, _, g, _) in enumerate(rows) if 0 < g < 2*size)
    total = sum(int(r[3] > 0) for r in rows[:fixed])
    past = record["through"] + LENGTH
    digits = record["digits"] + growth.count("1")
    lo = min(a for a, b in states.values())
    hi = max(b for a, b in states.values())
    last = past + len(rows)-1
    p = prices(states)
    # One more width increment can be forced without deciding alignment.
    next_gains, potential = set(), []
    for q, bounds in states.items():
        for _, _, hit, low, high in streams({q: bounds}, len(q)):
            next_gains.update((low, high))
            if hit:
                potential.append(encode(q))
    check(len(next_gains) == 1 and len(potential) == rows[-1][-1], "last addition")
    check(all(x.startswith("6833895456369") for x in potential), "candidate prefixes")
    return dict(start=record["through"], start_digits=record["digits"],
                start_sha256=record["final_ends_sha256"], archive=db.digest(ARCHIVE),
                segment=segment, cap=c.CAP, first_steps=LENGTH, first_gains=growth.count("1"),
                growth_sha256=c.orbit.digest(growth), mismatch_sha256=c.orbit.digest(mismatch),
                checkpoint=past, checkpoint_digits=digits, sums=encode(seed),
                split_exponents=c.split_counts(seed), budget=BUDGET, clear=len(rows)-1,
                through=last, first_ambiguous_gain=past+fixed+1,
                exact_through=past+fixed, exact_digits=digits+total,
                gain_range=[lo, hi], digits_range=[digits+lo, digits+hi],
                next_digits=digits+next_gains.pop(), tentative_inputs=sorted(potential),
                tried=2*sum(r[1] for r in rows), prefixes=len(states),
                prefixes_sha256=terminal_digest(states), first_possible=rows[-1][4],
                endpoint=p, joint_saving=last-2*(digits-3)-p["joint_with_twice_gains"],
                frequency_intercept=23*p["frequency"]+22,
                fields=["pairs", "input_states", "output_states", "gains", "aligned"],
                rows_sha256=c.orbit.digest(json.dumps(rows, separators=(",", ":"))),
                last_rows=rows[fixed:])


def calculate(record, word):
    with TemporaryDirectory() as folder:
        run, last = c.play(Path(folder), word, count=1, steps=LENGTH, generate=True)
    (segment, growth, mismatch), = run
    seed = c.opposite(last.encode("ascii"), segment[1])
    print("Replayed the reference and the carry audit.", flush=True)
    rows, states = native(seed, BUDGET, LIMIT)
    print("Checking the frontier by independent decimal addition.", flush=True)
    check((rows, states) == replay(seed, BUDGET, LIMIT), "frontier disagreement")
    return summarize(record, segment, growth, mismatch, seed, rows, states)


def controls():
    for q, cap, length in [(bytes([9]), 18, 4), (bytes([10, 9, 9]), 19, 9),
                           (bytes([18, 17, 11, 0, 0, 2, 14]), 20, 25),
                           (bytes([1, 7, 9, 12, 9, 8]), 32, 24)]:
        check(native(q, cap, length) == replay(q, cap, length), "small boundary")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chain", type=Path, help="compare the boundary with segment 200")
    parser.add_argument("--verify", action="store_true", help="replay the leg and the frontier")
    parser.add_argument("--write", action="store_true", help="replace the verified result")
    args = parser.parse_args()
    check(not args.write or (args.chain and args.verify), "--write needs --chain and --verify")
    record = json.loads(c.REPORT.read_text())
    controls()
    word = start(record, args.chain)
    if args.verify:
        out = calculate(record, word)
        store(REPORT, out, args.write)
        print("Through", out["through"], "steps. Digit interval", out["digits_range"])
    else:
        data = json.loads(REPORT.read_text())
        seed = bytes(DIGITS.index(s) for s in data["sums"])
        check(data["archive"] == db.digest(ARCHIVE) and data["start"] == record["through"]
              and data["split_exponents"] == c.split_counts(seed), "summary disagrees")
        print("Checked the boundary and small controls. Use --verify for the full calculation.")


if __name__ == "__main__":
    main()
