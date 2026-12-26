"""Check the six- and eight-step paired returns from raw digit lines.

The default verification uses integer arithmetic only. --search reconstructs
the words with paired_short. --lean checks their theorems and both exports.
"""
from __future__ import annotations

import argparse
from io import BytesIO
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_seeds as pairs, verify_catalogue_export as replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DIGITS = ROOT / "results/short_cycles.txt"
REPORT = ROOT / "results/short_cycles.json"
LEAN = ROOT / "results/short_cycles_lean.json"
NAME = "ShortCycles"
SOURCE = ROOT / "formal" / (NAME + ".lean")

# Base, overflows, carries, parity, exterior width, center radius.
JOBS = (
    (114, "01010101", "10101010", 0, 73, 63),
    (126, "01010101", "10101010", 0, 28, 63),
    (242, "01010101", "01010101", 0, 170, 177),
    (668, "001001", "011011", 0, 10, 312),
    (834, "01010101", "10101010", 0, 93, 320),
    (1172, "001001", "001001", 0, 47, 192),
    (10113, "001001", "001001", 0, 18, 77),
    (33473, "001001", "001001", 0, 44, 307),
)


def read():
    return [tuple(map(int, line.split(","))) for line in DIGITS.read_text().splitlines()]


def source(seeds):
    terms = "".join(pairs.theorem(job, seed) for job, seed in zip(JOBS, seeds, strict=True))
    return pairs.ct.PREAMBLE + terms + "\nend Catalogue\n"


def split_orbits(job, seed):
    """Compare phase four with the new seed at the same length."""
    b, bits, _, _, w, _ = job
    check(bits == "01010101", "alternating schedule")
    rows = pairs.phases(job, seed)
    u, a = rows[4]
    v = pairs.insert(seed, w, rows[0][1], b, 1)
    check(a == rows[0][1] and u[:w] == v[:w] and u[-w:] == v[-w:], "unequal outer words")
    i = next((j for j in range(w, len(u)-w) if u[j] != v[j]), None)
    check(i is not None, "four-step collapse")
    return dict(base=b, offset=i-w, phase_four=u[i], next_seed=v[i])


def verify(seeds, *, write=False):
    buf = BytesIO()
    report = pairs.survey(JOBS, seeds, buf)
    report["disjoint_orbits"] = [split_orbits(j, x) for j, x in zip(JOBS, seeds, strict=True)
                                 if len(j[1]) == 8]
    lean = source(seeds)
    if write:
        DIGITS.write_bytes(buf.getvalue())
        SOURCE.write_text(lean)
    else:
        check(buf.getvalue() == DIGITS.read_bytes(), "digit lines")
        check(lean == SOURCE.read_text(), "Lean source")
    store(REPORT, report, write)
    return report


def formal(folder, report):
    folder.mkdir(parents=True, exist_ok=True)
    kernels = replay.Kernels(folder)
    kernels.common()
    (folder / SOURCE.name).write_bytes(SOURCE.read_bytes())
    rows = report["entries"]
    kernels.export(NAME, [row["base"] for row in rows])
    proof = replay.replay(kernels, NAME, rows, controls=True)
    return dict(inputs={"formal/" + m + ".lean": replay.digest(ROOT / "formal" / (m + ".lean"))
                        for m in replay.MODULES},
                digit_index_sha256=replay.digest(REPORT), modules={NAME: proof})


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path, help="keep Lean modules and exports in this folder")
    ap.add_argument("--write", action="store_true", help="replace the requested results")
    args = ap.parse_args()
    if args.keep and not args.lean:
        ap.error("--keep needs --lean")
    if args.write and not (args.search or args.lean):
        ap.error("--write needs --search or --lean")
    seeds = list(pairs.generate(args.bin_dir / "paired_short", JOBS)) if args.search else read()
    report = verify(seeds, write=args.search and args.write)
    print("Verified", report["bases"], "bases and", report["digits"], "digits", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, formal(args.keep or Path(tmp), report), args.write)


if __name__ == "__main__":
    main()
