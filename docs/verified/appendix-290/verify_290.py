#!/usr/bin/env python3
"""Reproduce a finite base-four experiment. Uses Python 3.10+ and a C++20 compiler."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REPORT = ROOT / "finite_290.json"
FINAL = ROOT / "state_4194304.bin"
LIMIT = 1 << 22
# Reference from results/positive_steps.json, field finite_290.
EARLIER = "31ac56772ec36b26646e3e77e4fb92f2553feb12b17d3fb0236bcd1bfcd5bd07"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def slow(seed):
    """Plain division, used for short controls without byte or word reordering."""
    ds = []
    n, reflected = seed, 0
    while n:
        n, r = divmod(n, 4)
        ds.append(r)
        reflected = 4 * reflected + r
    miss = next((i for i, x in enumerate(ds) if x != ds[-i-1]), -1)
    return reflected, len(ds), miss


FLIPS = bytes(slow(x + 256)[0] // 4 for x in range(256))


def back(n):
    """Reverse full octets, then drop only the digits padded at the top."""
    bits = n.bit_length()
    size = (bits + 7) // 8
    r = int.from_bytes(n.to_bytes(size, "little").translate(FLIPS), "big")
    return r >> ((8 * size - bits) & ~1)


def as_be(n):
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def controls(exe):
    rng = random.Random(290)
    group = [(i, 20) for i in range(1, 319)]
    for width in [*range(1, 132), 255, 256, 257, 1023, 1024, 1025]:
        low = 4 ** (width - 1)
        # Trailing zeros, carries through whole limbs, and random boundary bits.
        group.extend((n, 5) for n in (low, 4*low-1, 3*low+1, rng.randrange(low, 4*low)))
    group.append((255, 0))
    inp = "".join(f"{n:x} {steps}\n" for n, steps in group)
    stream = iter(subprocess.check_output([exe], input=inp.encode()).splitlines())
    observed = {}
    rows = 0
    for seed, steps in group:
        x = seed
        hits = []
        for j in range(steps + 1):
            cols = next(stream).split()
            r, digits, miss = slow(x)
            require(r == back(x) and list(map(int, cols[:3])) == [j, digits, miss], (seed, j))
            saved = j in (0, steps) or (j & (j-1)) == 0
            require(cols[3:] == ([f"{x:x}".encode()] if saved else []), "control integer")
            if miss < 0:
                hits.append(j)
            rows += 1
            x += r
        if seed <= 318 and steps == 20:
            observed[seed] = hits
    require(next(stream, None) is None, "extra rows")
    first = {n: next((t for t in ts if t), None) for n, ts in observed.items()}
    require(max(first[n] for n in range(1, 255)) == 16, "small first hit")
    require(observed[255] == [0], "conventions")
    require([n for n in range(256, 319) if first[n] is None] == [290, 318], "gap")
    for bad in (b"0 1", b"001 2", b"-1 1", b"1 -1", b"1 4g", b"1", b"1 18446744073709551616"):
        test = subprocess.run([exe], input=bad, capture_output=True)
        require(test.returncode == 1 and not test.stdout, "invalid input accepted")
    print("Short controls passed", len(group), "cases,", rows, "states and 7 invalid inputs", flush=True)
    return {"cases": len(group), "states": rows, "invalid": 7}


def read_trace(lines, limit, independent):
    """Check the exact first unequal digit pair at every step, from both ends."""
    raw_hash = sha256()
    hist = Counter()
    checkpoints, records = [], []
    largest = -1
    x = 290
    prev_width = 5
    final = None
    for j in range(limit + 1):
        line = next(lines, b"")
        raw_hash.update(line)
        cols = line.split()
        save = j in (0, 100000, limit) or (j & (j-1)) == 0
        require(len(cols) == 3 + save, f"missing or malformed state {j}")
        t, width, matched = map(int, cols[:3])
        require(t == j and width in (prev_width, prev_width + 1), f"index or width at {j}")
        require(0 <= matched < width // 2, f"palindrome or invalid mismatch at {j}")
        prev_width = width
        if independent:
            reflected = back(x)
            w = (x.bit_length() + 1) // 2
            # The native scan reads the low end. Python reads the HIGH end.
            diff = x ^ reflected
            require(diff and w == width and w - (diff.bit_length() + 1) // 2 == matched,
                    f"independent integer at {j}")
        hist[matched] += 1
        if matched > largest:
            largest = matched
            records.append(dict(step=j, matched_pairs=matched, digits=width))
        if save:
            n = int(cols[3], 16)
            require((n.bit_length() + 1) // 2 == width and (not independent or n == x),
                    f"checkpoint value at {j}")
            final = as_be(n)
            fingerprint = sha256(final).hexdigest()
            checkpoints.append(dict(step=j, digits=width, integer_be_sha256=fingerprint))
            if j == 100000:
                require(width == 46096 and fingerprint == EARLIER, "archive mismatch at 100000")
            if j >= 100000:
                print("Checked through", j, "digits", width, "longest match", largest, flush=True)
        if independent and j < limit:
            x += reflected
    require(next(lines, None) is None, "trailing states")
    info = dict(seed=290, base=4, first=0, through=limit, states=limit+1, palindrome_hits=0,
                first_mismatch_histogram={str(k): v for k, v in sorted(hist.items())},
                longest_matched_prefix=largest, records=records, checkpoints=checkpoints,
                status="finite only, unresolved beyond limit", stdout_sha256=raw_hash.hexdigest())
    return info, final


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", default="g++")
    p.add_argument("--ubsan", action="store_true")
    opts = p.add_mutually_exclusive_group()
    opts.add_argument("--write", action="store_true", help="regenerate supplement from both implementations")
    opts.add_argument("--native-only", action="store_true", help="verify C++ trace against the saved audit")
    opts.add_argument("--controls-only", action="store_true")
    args = p.parse_args()
    flags = ["-std=c++20", "-O3", "-Wpedantic", "-Wall", "-Wextra", "-Werror"]
    if args.ubsan:
        flags.extend(["-fsanitize=undefined", "-fno-sanitize-recover=all"])
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "quaternary"
        subprocess.run([args.compiler, *flags, ROOT / "quaternary.cpp", "-o", exe], check=True)
        tested = controls(exe)
        if args.controls_only:
            return
        print("Computing", LIMIT, "additions in C++", flush=True)
        with tempfile.TemporaryFile(dir=tmp) as stream:
            subprocess.run([exe], input=f"{290:x} {LIMIT}\n".encode(), stdout=stream, check=True)
            stream.seek(0)
            info, binary = read_trace(stream, LIMIT, not args.native_only)
    info["controls"] = tested
    info["inputs"] = {name: sha256((ROOT / name).read_bytes()).hexdigest()
                      for name in ("quaternary.cpp", "verify_290.py")}
    report = json.dumps(info, indent=2, sort_keys=True) + "\n"
    if args.write:
        REPORT.write_bytes(report.encode())
        FINAL.write_bytes(binary)
    require(REPORT.read_bytes() == report.encode() and FINAL.read_bytes() == binary, "audit mismatch")
    print("Verified finite base-four run for 290 through", LIMIT,
          "with", "saved trace digest" if args.native_only else "full independent Python replay")


if __name__ == "__main__":
    main()
