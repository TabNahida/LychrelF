"""Finite, independent checkpoints for the four sixteen-bit referrals."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.binary_frontier import PIVOTS  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/binary_stretches.json"
STEPS = 1 << 22
WIDTH = 2_387_000
PREFIX = 1 << 16


def independent(n, steps):
    """Plain integer check; reverse each byte and read it in reverse byte order."""
    table = bytes(int(f"{i:08b}"[::-1], 2) for i in range(256))
    x = n
    first = extra = last = span = pos = 0
    d = x.bit_length()
    for t in range(steps+1):
        k = (d+7)//8
        rev = int.from_bytes(x.to_bytes(k, "little").translate(table), "big") >> (8*k-d)
        if t and not first and x == rev:
            first = t
        if (t >= 16 and t & (t-1) == 0) or t == steps:
            yield n, t, first, d, extra, last, span, pos, x
        x += rev
        width = x.bit_length()
        if t % 2 == 0 and width > d:
            if (t-last)//2 > span:
                span, pos = (t-last)//2, last
            extra += 1
            last = t+2
        d = width


def read(text):
    for line in text.splitlines():
        *fields, word = line.split()
        check(len(fields) == 8, "checkpoint columns")
        yield (*map(int, fields), int(word, 16))


def extra(x, t, width):
    """Extend to the first visit to a *common* bit length, without comparing hashes."""
    table = bytes(int(f"{i:08b}"[::-1], 2) for i in range(256))
    t0 = t
    first_extra = None
    while x.bit_length() < width:
        d = x.bit_length()
        w = (d+7)//8
        y = int.from_bytes(x.to_bytes(w, "big").translate(table), "little") >> (8*w-d)
        check(x != y, "palindrome on extension")
        x += y
        if t % 2 == 0 and x.bit_length() == d+1 and first_extra is None:
            first_extra = t
        t += 1
    check(x.bit_length() == width and t > t0 and first_extra is not None, "short extension")
    return x, t, first_extra


def digest(x):
    return sha256(f"{x:x}".encode()).hexdigest()


def summarize(n, rows, limit=STEPS, target=WIDTH):
    # Both the GMP search and Python comparison produce full checkpoint values.
    out = []
    check([s[1] for s in rows] == [1 << j for j in range(4, limit.bit_length())],
          "checkpoint times")
    for seed, t, first, d, jumps, last, span, pos, x in rows:
        check(first == 0 and seed == n, "unexpected seed or palindrome")
        check(n.bit_length()+t//2+jumps == d == x.bit_length(), "overflow count")
        check(last % 2 == pos % 2 == 0 and pos+2*span < last <= t, "gap endpoints")
        out.append(dict(step=t, bits=d, optional=jumps, last_at=last-2,
                        longest_completed_wait=span, wait_start=pos, hex_sha256=digest(x)))
    y, t, first = extra(rows[-1][-1], limit, target)
    return (dict(seed=n, checkpoints=out, next_optional=first, at_width=t,
                 last_32_bits=f"{y & 0xffffffff:08x}", at_width_sha256=digest(y)), y)


def combine(results, limit=STEPS, target=WIDTH):
    check(len({y for _, y in results}) == len(PIVOTS), "earlier merger possible")
    check(len({item["last_32_bits"] for item, _ in results}) == len(PIVOTS),
          "endings alone do not separate")
    check(tuple(item["seed"] for item, _ in results) == PIVOTS, "seed ordering")
    return dict(steps=limit, common_bits=target, rows=[item for item, _ in results])


def run(folder, full=False):
    results = []
    for n in PIVOTS:
        rows = list(read(subprocess.check_output(
            [folder/"binary_frontier", str(n), str(STEPS)], text=True)))
        limit = STEPS if full else PREFIX
        check([s for s in rows if s[1] <= limit] == list(independent(n, limit)),
              "independent checkpoint mismatch")
        results.append(summarize(n, rows))
        print(n, "first reached", WIDTH, "bits at step", results[-1][0]["at_width"], flush=True)
    return combine(results)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--full", action="store_true", help="also redo every step with Python integers")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not args.full:
        ap.error("--write requires --full")
    store(REPORT, run(args.native, args.full), args.write)


if __name__ == "__main__":
    main()
