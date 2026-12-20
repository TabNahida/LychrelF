#!/usr/bin/env python3
"""Audit arbitrary prefix counts against independent native digit classes."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from gap import total, histogram  # noqa: E402

REPORT = ROOT / "prefix_counts.json"
LIMIT = 1 << 20
PROOF = ROOT.parent / "LychrelF-proofs-825bf77add70.zip"
SOURCE_HASH = "7b92c5851ffa3dfa1bdba17e776aad14e10006d80be9f839fa85333d5b5dd4f1"


def check(ok, why):
    if not ok:
        raise ValueError(why)


def gaps(exe, bases):
    # The GMP implementation enumerates all preimage classes through A.
    # It tests positive-time hits by forward addition and checks whether
    # every digit pair of a clear class admits an equal splitting.
    raw = "".join(f"{b} 0\n" for b in bases).encode()
    lines = iter(subprocess.check_output([exe], input=raw).splitlines())
    for b in bases:
        check(next(lines) == f"B {b} 0".encode(), "batch header")
        widths = []
        for w in range(3, 7):
            row = next(lines).split()
            check(len(row) == 7 and row[:2] == [b"W", str(w).encode()], "width")
            widths.append(int(row[-2]) - int(row[-1]))
        end = next(lines).split()
        check(len(end) == 6 and end[0] == b"E", "footer")
        g = int(end[-2]) - int(end[-1])
        check(g == sum(widths) and min(widths) >= 0, "width total")
        yield b, g
    check(next(lines, None) is None, "trailing data")


def dyadic(n):
    return 33*(1 << (n-3))-4*n-9-sum((n-1)//j for j in range(3, n, 2))


def uneven_tests():
    rng = random.Random(1048576)
    counts = 0
    for n in list(range(3, 129)) + [151, 256, 521, 1024, 4096, 8192]:
        b = 1 << n
        check(total(b) == dyadic(n), n)
        for x in (b-1, b, b+1, b+2, b+rng.randrange(b), 2*b-2):
            h = histogram(x)
            check(total(x) == sum(k*v for k, v in h.items()), (n, "weighted total"))
            counts += 1
    return counts


def audit(exe, proof):
    hist = Counter()
    samples = []
    digest = sha256()
    s = 0
    for lo in range(2, LIMIT+1, 4096):
        upper = min(lo+4095, LIMIT)
        for b, g in gaps(exe, range(lo, upper+1)):
            s += g
            hist[g] += 1
            digest.update(f"{b} {g}\n".encode())
            check(s == total(b), f"sum at {b}")
            if b <= 4096 or b % 4096 in (0, 1) or (b+1) & b == 0:
                check(histogram(b) == dict(hist), f"histogram at {b}")
                if b in (3, 5, 10, 31, 1000, 1024, 4095, 1000000, LIMIT):
                    samples.append(dict(bound=b, total=s, histogram=dict(sorted(hist.items()))))
        if upper == LIMIT or (upper-1) % (1 << 17) == 0:
            print("Compared through", upper, flush=True)
    check(s == proof["positive_minus_strict"], "core interval")
    # Include both sides of carry and valuation boundaries. Even with a
    # 521-bit radix restrict this batch to manageable numbers of classes.
    more = set()
    for n in [22, 27, 32, 41, 48, 51, 61, 64, 80, 127, 151, 257, 521]:
        q = 1 << n
        more.update([q-1, q, q+3, q+11, 3*q-1])
        if n <= 80:
            more.add(q+1)
        for a in range(1, n//3+1):
            if n % a == 0 and (n//a) % 2:
                t = (q+1)//((1 << a)+1)
                more.add((t << (a+1))-1)
    for b, g in gaps(exe, sorted(more)):
        check(total(b)-total(b-1) == g, "sparse difference")
        delta = Counter(histogram(b))
        delta.subtract(histogram(b-1))
        check({k: v for k, v in delta.items() if v} == {g: 1}, "sparse distribution")
    return dict(first=2, through=LIMIT, tested_prefixes=LIMIT-1, total=s,
                ordered_gaps_sha256=digest.hexdigest(), samples=samples, sparse_bases=len(more),
                largest_sparse_base=str(max(more)), dyadic_and_nearby_controls=uneven_tests(),
                scope="Clear incoming paths only. The count is conditional on the seven-digit target.",
                inputs={"five_chains.cpp": SOURCE_HASH,
                        **{k: sha256((ROOT / k).read_bytes()).hexdigest()
                           for k in ("gap.py", "verify_gap.py")}})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--proof", type=Path, default=PROOF)
    p.add_argument("--write", action="store_true")
    p.add_argument("--compiler", default="g++")
    args = p.parse_args()
    with zipfile.ZipFile(args.proof) as z:
        src = z.read(PROOF.stem+"/scripts/five_chains.cpp")
        baseline = json.loads(z.read(PROOF.stem+"/results/inverse_interval.json"))
    check(sha256(src).hexdigest() == SOURCE_HASH == baseline["sources"]["five_chains.cpp"], "GMP source")
    with tempfile.TemporaryDirectory() as tmp:
        cpp, exe = Path(tmp) / "five_chains.cpp", Path(tmp) / "five_chains"
        cpp.write_bytes(src)
        subprocess.run([args.compiler, "-std=c++20", "-O2", cpp, "-o", exe, "-lgmpxx", "-lgmp"],
                       check=True)
        report = audit(exe, baseline)
    raw = (json.dumps(report, sort_keys=True, indent=2)+"\n").encode()
    if args.write:
        REPORT.write_bytes(raw)
    check(REPORT.read_bytes() == raw, "stored prefix audit")
    print("Verified", report["tested_prefixes"], "prefix sums and", report["sparse_bases"],
          "additional bases with GMP. Total", report["total"])


if __name__ == "__main__":
    main()
