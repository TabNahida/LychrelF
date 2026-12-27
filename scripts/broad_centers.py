"""Alternating eight-step returns found by full-path depth-first search."""
from __future__ import annotations

import argparse
from io import BytesIO
import lzma
from math import comb
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import center_branches as branches, paired_seeds as pairs, mixed_centers as mix  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DIGITS = ROOT/"results/broad_centers.txt.xz"
REPORT = ROOT/"results/broad_centers.json"
LEAN = ROOT/"results/broad_centers_lean.json"

# Base, carry pair at the exterior, width at each end, radius, visits to first hit.
CASES = (
    (8762, "01", 878, 133546, 10_424_009_042),
    (22242, "10", 3654, 40178, 7_350_007_830),
    (29754, "10", 10053, 54606, 7_663_252_514),
    (42626, "01", 1387, 12703, 448_851_633),
    (63870, "10", 41464, 15937, 514_256_918),
    (90866, "01", 23961, 11882, 1_864_069_610),
)
JOBS = tuple((b, "01"*4, c*4, 0, w, r) for b, c, w, r, _ in CASES)


def read():
    with lzma.open(DIGITS, "rt", encoding="ascii") as src:
        return [tuple(map(int, line.split(","))) for line in src]


def search(folder):
    seeds = []
    for job, (b, c, _, _, visits) in zip(JOBS, CASES, strict=True):
        p = subprocess.run([folder/"center_branches"], input=f"B {b} {c} {visits}\n",
                           capture_output=True, text=True, check=True)
        rows = iter(p.stdout.splitlines())
        seeds.append(pairs.decode(rows, job))
        check(next(rows, None) is None, "unexpected search output")
        last = p.stderr.splitlines()[-1].split()
        check(last[:4] == [str(b), "center", str(job[5]), str(visits)], "traversal changed")
        print("Reconstructed", b, flush=True)
    return seeds


def source(job, x):
    # The largest encoded digit stream is over three million bits.
    return branches.source(job, x).replace("exponentiation.threshold 262144",
                                            "exponentiation.threshold 1048576")


def lower_bound(job, seed, digits=1_000_000):
    """Decode the two choices, then count pads and wrappers in either order."""
    phase = mix.phases([(job, seed)])[0]
    marker = mix.markers(phase)
    w, r = job[4:]
    n = digits//2 - w
    total = sum((2 << j) * comb(n-r-2*r*j, j)
                for j in range((n-r)//(2*r+1)+1))
    check(total == mix.count([r, r], n), "wrapper count")
    return {"base": job[0], "marker": marker, "digits": digits, "disjoint": total}


def verify(seeds, write=False):
    buf = BytesIO()
    report = pairs.survey(JOBS, seeds, buf)
    report["visits"] = [n for *_, n in CASES]
    report["alignment"] = [branches.align(j, x) for j, x in zip(JOBS, seeds, strict=True)]
    report["mixed"] = [lower_bound(j, x) for j, x in zip(JOBS, seeds, strict=True)]
    if write:
        DIGITS.write_bytes(lzma.compress(buf.getvalue()))
    check(lzma.decompress(DIGITS.read_bytes()) == buf.getvalue(), "changed digits")
    store(REPORT, report, write)
    return report


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    seeds = search(args.native) if args.search else read()
    report = verify(seeds, args.search and args.write)
    print("Verified", report["bases"], "bases and", report["digits"], "digits", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = branches.formal(Path(tmp), report, seeds, jobs=JOBS, title="Broad",
                                    text=source, index=REPORT)
            store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
