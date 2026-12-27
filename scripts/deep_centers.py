"""Strict Lychrel families with long centers in alternating eight-step returns.

Check the integer identities and the normalized steps without searching.
--search replays the C++ breadth-first paths. --lean reconstructs all
Lean sources and independently replays the exported theorems.
"""
from __future__ import annotations

import argparse
from io import BytesIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_seeds as pairs, switch_codes, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.short_cycles import split_orbits  # noqa: E402

DIGITS = ROOT / "results/deep_centers.txt"
REPORT = ROOT / "results/deep_centers.json"
LEAN = ROOT / "results/deep_centers_lean.json"
NAME = "DeepCenters01"

# Base, two carries repeated four times, exterior width, center radius, limit.
CASES = (
    (5954, "01", 959, 2120, 650000000),
)
JOBS = tuple((b, "01"*4, c*4, 0, w, r) for b, c, w, r, _ in CASES)


def read():
    return [tuple(map(int,line.split(","))) for line in DIGITS.read_text().splitlines()]


def search(folder):
    data = "".join(f"W {b} {c} {limit}\n" for b, c, _, _, limit in CASES)
    path = subprocess.check_output([folder/"deep_centers"],text=True,input=data)
    records = iter(path.splitlines())
    seeds = [pairs.decode(records,j) for j in JOBS]
    check(next(records,None) is None, "extra path")
    return seeds


def verify(seeds, write=False):
    buf = BytesIO()
    report = pairs.survey(JOBS,seeds,buf)
    report["disjoint_orbits"] = [split_orbits(j,x) for j,x in zip(JOBS,seeds,strict=True)]
    report["switches"] = [switch_codes.record("deep_centers",j,x)
                          for j,x in zip(JOBS,seeds,strict=True)]
    if write:
        DIGITS.write_bytes(buf.getvalue())
    check(buf.getvalue() == DIGITS.read_bytes(), "digit file")
    store(REPORT,report,write)
    return report


def source(seeds):
    body = "".join(pairs.theorem(j,x) for j,x in zip(JOBS,seeds,strict=True))
    return pairs.ct.PREAMBLE+body+"\nend Catalogue\n"


def formal(folder, report, seeds):
    folder.mkdir(parents=True,exist_ok=True)
    kernels = replay.Kernels(folder)
    kernels.common()
    (folder/(NAME+".lean")).write_text(source(seeds))
    rows = report["entries"]
    kernels.export(NAME, [row["base"] for row in rows])
    proof = replay.replay(kernels,NAME,rows,controls=True)
    return dict(inputs={"formal/"+m+".lean": replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in replay.MODULES},
                digit_index_sha256=replay.digest(REPORT), modules={NAME:proof})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search",action="store_true")
    ap.add_argument("--bin-dir",type=Path,default=ROOT/"build/native")
    ap.add_argument("--lean",action="store_true")
    ap.add_argument("--keep",type=Path,help="store reconstructed Lean modules and exports here")
    ap.add_argument("--write",action="store_true")
    args = ap.parse_args()
    if args.keep and not args.lean:
        ap.error("--keep needs --lean")
    if args.write and not (args.search or args.lean):
        ap.error("--write needs --search or --lean")
    seeds = search(args.bin_dir) if args.search else read()
    report = verify(seeds, args.search and args.write)
    print("Verified",report["bases"],"bases and",report["digits"],"digits",flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN,formal(args.keep or Path(tmp),report,seeds),args.write)


if __name__ == "__main__":
    main()
