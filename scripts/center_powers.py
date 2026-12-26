"""Three strict Lychrel examples from repeated exterior schedules.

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

DIGITS = ROOT / "results/center_powers.txt"
REPORT = ROOT / "results/center_powers.json"
LEAN = ROOT / "results/center_powers_lean.json"
NAME = "CenterReturns01"

# Base, primitive growth word, carry word, number of L..H groups,
# exterior width, center radius, search budget.
CASES = (
    (1446, "00001", "01001", 1, 71, 161, 2500000),
    (1794, "01", "10", 2, 853, 1153, 90000000),
    (3702, "01", "10", 2, 632, 2144, 125000000),
)
JOBS = tuple((b,s*(2*k),c*(2*k),0,w,r) for b,s,c,k,w,r,_ in CASES)


def read():
    return [tuple(map(int,line.split(","))) for line in DIGITS.read_text().splitlines()]


def search(folder):
    data = "".join(f"W {b} {bits} {limit} {c} {k}\n" for b,bits,c,k,_,_,limit in CASES)
    path = subprocess.check_output([folder/"center_powers"],text=True,input=data)
    records = iter(path.splitlines())
    seeds = [pairs.decode(records,j) for j in JOBS]
    check(next(records,None) is None, "extra path")
    return seeds


def verify(seeds, write=False):
    buf = BytesIO()
    report = pairs.survey(JOBS,seeds,buf)
    report["disjoint_orbits"] = [split_orbits(j,x) for j,x in zip(JOBS,seeds,strict=True)
                                 if len(j[1]) == 8]
    report["switches"] = [switch_codes.record("center_powers",j,x)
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
