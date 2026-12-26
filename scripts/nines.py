"""Independent packed-decimal replay of the all-nines bound.

The native scan uses one byte per digit. Here a single Python integer
contains the entire word, in packed binary-coded decimal (BCD).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import islice
from pathlib import Path
from struct import Struct
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

BONUS = 10_000
CAP = 60_000
ROW = Struct("<IIIII")
SWAP = bytes(16*(x % 16)+x//16 for x in range(256))


def pack(x, width):
    return x.to_bytes((width+1)//2, "little")


def mirror(x, width):
    raw = pack(x, width).translate(SWAP)
    return int.from_bytes(raw, "big") >> (4*(width % 2))


def advance(x, y, ones, carry_in=0):
    """Bias each digit by 6 so that 16 is the decimal carry threshold.

    The low bit of each biased sum digit, XOR the two input bits, is
    the carry entering that position. Keep the bias only on carried
    digits where the underlying binary addition already subtracted 16.
    """
    z = x+y+6*ones+carry_in
    carry_out = ((x ^ y ^ z) >> 4) & ones
    return z-6*(ones-carry_out)


def starts(bonus, cap):
    """Emit last visits to each coefficient width, then the boost witness."""
    u = ones = g = 0
    for s in range(cap+1):
        if s-2*g >= bonus:
            yield g, s, u, None
            return
        v = advance(u, 9*ones-mirror(u, g), ones, 1)
        if v.bit_length() > 4*g:
            if g >= 4:
                yield g, s, u, 2*g+bonus-1
            g += 1
            ones = 16*ones+1
        u = v
    raise ValueError("coefficient cap reached")


def tail(job):
    d, start, u, end = job
    if end is None:
        return ROW.pack(d, start, d, 0, 0) + pack(u, d)
    # At the last visit with g=D the seed orbit is u followed by its
    # digitwise nines' complement, with the latter padded to width D.
    width = 2*d
    ones = (1 << (4*width))//15
    x = (u << (4*d)) + 9*((1 << (4*d))//15)-u
    y = mirror(x, width)
    best = 0
    when = 0
    for t in range(start+1, end+1):
        x = advance(x, y, ones)
        if x.bit_length() > 4*width:
            width += 1
            ones = 16*ones+1
        y = mirror(x, width)
        delta = x ^ y
        if not delta:
            raise ValueError(f"palindrome at D={d}, t={t}")
        matches = 0 if delta & 15 else ((delta & -delta).bit_length()-1)//4
        if not when or matches > best:
            best, when = matches, t
    check(end >= start, "tail endpoints out of order")
    return ROW.pack(d, start, width, best, when) + pack(x, width)


def replay(path, bonus, cap, workers):
    # Limit outstanding large integers and propagate abrupt worker failures.
    jobs = starts(bonus, cap)
    count = 0
    with ProcessPoolExecutor(max_workers=workers) as pool, path.open("wb") as stream:
        while batch := list(islice(jobs, 512)):
            for row in pool.map(tail, batch, chunksize=4):
                stream.write(row)
                count += 1
                if count % 2000 == 0:
                    print("Python checked", count, "widths", file=sys.stderr, flush=True)


def compare(py, native, bonus):
    digest = sha256()
    steps = high = 0
    record = None
    with py.open("rb") as f, native.open("rb") as other:
        d = 4
        while True:
            head = f.read(ROW.size)
            check(len(head) == ROW.size, "missing cutoff")
            i, s, width, pairs, time = ROW.unpack(head)
            check(i == d, f"unexpected width {i}, expected {d}")
            raw = f.read((width+1)//2)
            check(len(raw) == (width+1)//2, "truncated record")
            row = head + raw
            check(other.read(len(row)) == row, f"replay mismatch for D={d}")
            digest.update(row)
            if width == d:
                check(width == d and s-2*d == bonus, "bad cutoff")
                check(not f.read(1) and not other.read(1), "extra data")
                break
            end = 2*d+bonus-1
            check(s < time <= end or (s == end and time == pairs == 0), "bad index")
            check(2*d <= width <= 2*d+end-s, "bad width")
            steps += end-s
            high = max(high, width)
            if record is None or pairs > record["pairs"]:
                record = dict(pairs=pairs, digits=d, time=time)
            d += 1
    return dict(bonus=bonus, minimum_digits=4, cutoff_digits=d, cutoff_step=s,
                coefficient_bcd_sha256=sha256(raw).hexdigest(),
                finite_widths=d-4, explicit_additions=steps, max_width=high,
                most_matching_outer_pairs_in_tails=record, stream_sha256=digest.hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=ROOT/"build/native/nines")
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--keep", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        out = args.keep or Path(tmp)
        out.mkdir(parents=True, exist_ok=True)
        py, native = out/"python.bcd", out/"native.bcd"
        subprocess.run([args.native, str(BONUS), str(CAP), native], check=True)
        replay(py, BONUS, CAP, args.workers)
        report = compare(py, native, BONUS)
        store(ROOT/"results/nines.json", report, args.write)
        print(report)


if __name__ == "__main__":
    main()
