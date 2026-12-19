#!/usr/bin/env python3
"""Reproduce four published Python outputs and cross-check native boundary cases."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import cli  # noqa: E402
from lychrelf.block_patterns import find_block_cycle  # noqa: E402
from lychrelf.core import is_palindrome  # noqa: E402
from lychrelf.patterns import find_affine_cycle  # noqa: E402
from scripts.native import executable  # noqa: E402
from scripts import native_scan as scan  # noqa: E402

REPORT = ROOT / "results/native_scan_replay.json"


def compare(path, data):
    expected = (ROOT / path).read_bytes()
    if (json.dumps(data, indent=2, ensure_ascii=False)+"\n").encode() != expected:
        raise ValueError("output differs from " + str(path))
    return sha256(expected).hexdigest()


def controls(folder):
    random = Random(196)
    jobs = []
    for b in (2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 35, 36, 37, 197, 2**32+1, 2**64-1):
        seeds = [0, b, 2*b, b*b-1, (b-1)*b+(b-2), b**17+2*b, random.getrandbits(381)]
        for i, n in enumerate(seeds):
            for block in (False, True):
                k = i*7
                jobs.append(scan.Job(b, n, n+1, k, k, 8, 4, 14, 3 if block else 1, block))
    for b, n in [(2, 22), (3, 103), (4, 318), (10, 196), (2, 29)]:
        for step in (0, 17, 28, 55, 121):
            for width in (1, 2, 4):
                jobs.append(scan.Job(b, n, n+1, step, step, 12, 4, 20, width, width > 1))
    rows = scan.schedule(jobs, bin_dir=folder)
    matched = 0
    for job, (_, row) in zip(jobs, rows, strict=True):
        states = cli.trajectory(job.start, job.base, job.steps)
        actual = (row["steps_completed"], row["final_length"], row["status"] == scan.PAL)
        if actual != (len(states)-1, len(states[-1]), is_palindrome(states[-1])):
            raise ValueError(f"trajectory mismatch {job}")
        fit = find_block_cycle if job.blocks else find_affine_cycle
        args = (job.width,) if job.blocks else ()
        expected = fit(states, job.periods, job.cycles, job.latest, *args)
        if row.get("pattern") != expected:
            raise ValueError(f"fit mismatch {job}")
        matched += expected is not None
    return dict(single_jobs=len(rows), empirical_matches=matched, largest_base=max(j.base for j in jobs))


def run(folder):
    paths = {}
    study = scan.study(range(2, 17), 1, 1025, 300, 2, 300, 12, folder)
    paths[str(scan.SAVED)] = compare(scan.SAVED, study)
    paths["results/known_examples.json"] = compare("results/known_examples.json",
                                                   scan.examples(bin_dir=folder))
    for all_seeds in (False, True):
        name = "results/block_followup" + ("_all" if all_seeds else "") + ".json"
        paths[name] = compare(name, scan.followup(all_survivors=all_seeds, bin_dir=folder))
    return dict(inputs={k: sha256((ROOT / k).read_bytes()).hexdigest() for k in
                        ("scripts/native_scan.cpp", "scripts/native_scan.py", "scripts/native.py",
                         "scripts/verify_native_scan.py", "lychrelf/cli.py", "lychrelf/patterns.py",
                         "lychrelf/block_patterns.py", "lychrelf/proofs.py")},
                original_files_reproduced=paths, individual_controls=controls(folder),
                study_counts={s: sum(r["counts"].get(s, 0) for r in study["bases"])
                              for s in (scan.PAL, scan.AFFINE, scan.OPEN)})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    with executable("native_scan", bin_dir=args.bin_dir, gmp=True, openmp=True) as exe:
        result = run(exe.parent)
    text = json.dumps(result, indent=2) + "\n"
    if args.write:
        REPORT.write_text(text)
    if REPORT.read_text() != text:
        raise ValueError("native scan report differs")
    print("Four byte-identical reports,", result["individual_controls"], result["study_counts"])
