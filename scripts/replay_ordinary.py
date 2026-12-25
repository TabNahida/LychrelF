#!/usr/bin/env python3
"""Recompute selected ordinary searches and compare with saved reports without overwriting."""
import argparse
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
GROUPS = {
    "catalog": ("ordinary_catalog",),
    "scan": ("verify_native_scan", "verify_positive_steps"),
    "coded": ("verify_ternary", "verify_base6_orbits", "verify_coded_orbits"),
    "pairs": ("certify_paired_periods", "verify_paired_periods", "verify_paired_preimages"),
    "temporal": ("verify_temporal_center", "verify_alternating_groups"),
    "growth": ("verify_growth_means",),
    "ancestry": ("verify_ancestry",),
    "walks": ("verify_paired_orbits", "verify_orbit_tensor", "verify_orbit_entropy"),
    "power": ("verify_neutral_tree", "verify_atg_strips", "verify_atg_entropy",
              "verify_power_ancestors", "verify_entrance_tensor", "verify_short_ancestors",
              "verify_six_cuts", "verify_entrance_times", "verify_five_chains", "verify_inverse_interval"),
    "lean": ("verify_coded_orbits --lean", "verify_coded_export", "verify_growth_export",
             "verify_formal_suite"),
    "catalogue_lean": ("verify_catalogue_export",),
}
EXTRA = ("lean", "catalogue_lean")


def commands(groups, bin_dir, workers=1):
    for group in groups:
        for name in GROUPS[group]:
            stem, *extra = name.split()
            if group == "catalogue_lean":
                extra.extend(["--workers", str(workers)])
            elif bin_dir is not None and group not in ("catalog", "coded", "lean"):
                extra.extend(["--bin-dir", str(bin_dir.resolve())])
            yield [sys.executable, "-B", "scripts/" + stem + ".py", *extra]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin-dir", type=Path,
                        help="prebuilt xmake binaries (build/native), otherwise compile per run")
    parser.add_argument("--groups", choices=GROUPS.keys(), nargs="+",
                        default=[name for name in GROUPS if name not in EXTRA])
    parser.add_argument("--workers", type=int, default=1, help="concurrent catalogue proof batches")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("at least one worker is required")
    for command in commands(dict.fromkeys(args.groups), args.bin_dir, args.workers):
        print("Running", *command[2:], flush=True)
        subprocess.run(command, cwd=ROOT, check=True)
    print("All selected reports reproduced")


if __name__ == "__main__":
    main()
