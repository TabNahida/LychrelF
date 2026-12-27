"""Explicit alternating eight-step Lychrel families found by depth-first search."""
from __future__ import annotations

import argparse
from itertools import combinations
from io import BytesIO
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import deep_centers, paired_seeds as pairs, switch_codes  # noqa: E402
from scripts import verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402
from scripts.short_cycles import split_orbits  # noqa: E402

DIGITS = ROOT / "results/center_branches.txt"
REPORT = ROOT / "results/center_branches.json"
LEAN = ROOT / "results/center_branches_lean.json"

# base, width at each end, center radius, search limit
CASES = (
    (5954, 959, 2925, 230_000_000),
    (17666, 6920, 9619, 660_000_000),
)
JOBS = tuple((b, "01"*4, "01"*4, 0, w, r) for b, w, r, _ in CASES)


def read():
    return [tuple(map(int, line.split(","))) for line in DIGITS.read_text().splitlines()]


def search(folder):
    inp = "".join(f"W {b} 01 {limit}\n" for b, _, _, limit in CASES)
    rows = iter(subprocess.check_output([folder/"center_branches"], input=inp,
                                       text=True).splitlines())
    seeds = [pairs.decode(rows, j) for j in JOBS]
    check(next(rows, None) is None, "unexpected search output")
    return seeds


def align(job, seed):
    """Normalize the fourth phase, check it from scratch, and align all starts."""
    b, _, _, _, w, radius = job
    groups = [(job, seed)]
    if b == 5954:
        groups.insert(0, (deep_centers.JOBS[0], deep_centers.read()[0]))
    rows = []
    for target, word in groups:
        check(target[:5] == job[:5] and target[5] <= radius, "unaligned centers")
        tab = switch_codes.rows(target, word)
        for i in (0, 4):
            state = tab[i]
            check((state.left, state.right, state.high) == (seed[:w], seed[-w:], (b-1)*int(job[2][-1])),
                  "incompatible exterior")
            pairs.certify(target, state.word([]))
            rows.append(state.word([0]*(radius-target[5])))
    # At phase zero every later full circuit inserts two more identical
    # pairs. A mismatch in the center moves inward but never disappears.
    different = []
    for u, v in combinations(rows, 2):
        check(len(u) == len(v) == len(seed), "width")
        j = next((i for i in range(w, len(u)-w) if u[i] != v[i]), None)
        check(j is not None, "duplicate normalized start")
        different.append([j+1, u[j], v[j]])
    return {"base": b, "width": len(seed), "orbits": len(rows),
            "first_differences": different}


def verify(seeds, write=False):
    buf = BytesIO()
    report = pairs.survey(JOBS, seeds, buf)
    report["disjoint_orbits"] = [split_orbits(j, x) for j, x in zip(JOBS, seeds, strict=True)]
    report["switches"] = [switch_codes.record("center_branches", j, x)
                          for j, x in zip(JOBS, seeds, strict=True)]
    report["alignment"] = [align(j, x) for j, x in zip(JOBS, seeds, strict=True)]
    if write:
        DIGITS.write_bytes(buf.getvalue())
    check(buf.getvalue() == DIGITS.read_bytes(), "digit file")
    store(REPORT, report, write)
    return report


def source(job, x):
    return pairs.ct.PREAMBLE+pairs.theorem(job, x)+"\nend Catalogue\n"


def record(modules, index=REPORT):
    return dict(inputs={"formal/"+m+".lean": replay.digest(ROOT/"formal"/(m+".lean"))
                        for m in replay.MODULES},
                digit_index_sha256=replay.digest(index), modules=modules)


def formal(folder, report, seeds, *, jobs=JOBS, title='Branch', text=source, index=REPORT):
    k = replay.Kernels(folder)
    k.common()
    modules = {}
    for job, x, row in zip(jobs, seeds, report["entries"], strict=True):
        name = f"{title}{job[0]}"
        (k.folder/f"{name}.lean").write_text(text(job, x))
        k.export(name, [job[0]])
        modules[name] = replay.replay(k, name, [row], controls=True)
    return record(modules, index)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write needs --search or --lean")
    seeds = search(args.native) if args.search else read()
    report = verify(seeds, args.search and args.write)
    print("Verified", report["bases"], "bases and", report["digits"], "digits", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, formal(Path(tmp), report, seeds), args.write)


if __name__ == "__main__":
    main()
