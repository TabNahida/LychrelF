"""Enumerate all short cores inside fixed outer words and two growing runs.

The default boundaries come from David Seal's published base-26 family.
Every success is certified for the full nonnegative run parameter.
"""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.symbolic_orbits import explore_affine_orbit


def initial_phase(prefix, core, suffix, base, minimum_run):
    runs = [(digit, 1, 0) for digit in prefix]
    runs += [(base - 1, minimum_run, 1)]
    runs += [(digit, 1, 0) for digit in core]
    runs += [(0, minimum_run, 1)]
    runs += [(digit, 1, 0) for digit in suffix]
    merged = []
    for digit, length, slope in runs:
        if merged and merged[-1][0] == digit:
            previous = merged[-1]
            merged[-1] = (digit, previous[1] + length, previous[2] + slope)
        else:
            merged.append((digit, length, slope))
    return {"digits_most_first": [d for d, _, _ in merged],
            "initial_lengths": [n for _, n, _ in merged],
            "growth_per_cycle": [s for _, _, s in merged]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, default=26)
    parser.add_argument("--prefix", default="1N5ELA6C")
    parser.add_argument("--suffix", default="D59ME5N")
    parser.add_argument("--widths", type=int, nargs="+", default=[0, 1, 2, 3])
    parser.add_argument("--minimum-run", type=int, default=3)
    parser.add_argument("--max-steps", type=int, default=16)
    parser.add_argument("--output", type=Path,
                        default=Path("results/base26_fixed_boundary_cores.json"))
    args = parser.parse_args()
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    if not 2 <= args.base <= 36 or args.minimum_run < 1 or args.max_steps < 1:
        parser.error("need base 2..36, positive minimum run and step bound")
    if any(width < 0 for width in args.widths):
        parser.error("core widths must be nonnegative")
    if not args.prefix or args.prefix[0] == "0":
        parser.error("prefix must be nonempty with nonzero first digit")
    try:
        prefix = [alphabet.index(d) for d in args.prefix.upper()]
        suffix = [alphabet.index(d) for d in args.suffix.upper()]
        if any(d >= args.base for d in prefix + suffix):
            raise ValueError("digit outside the base")
    except ValueError as error:
        parser.error(str(error))
    rows, successes, summaries = [], [], []
    for width in dict.fromkeys(args.widths):
        counts = Counter()
        for core in product(range(args.base), repeat=width):
            phase = initial_phase(prefix, core, suffix, args.base, args.minimum_run)
            report = explore_affine_orbit(args.base, phase, args.max_steps)
            reason = (report["status"] if report["status"] == "verified_symbolic_orbit"
                      else report["reason"])
            counts[reason] += 1
            row = {"core": "".join(alphabet[d] for d in core), "width": width,
                   "status": report["status"], "reason": reason,
                   "steps_verified": report["steps_verified"]}
            if report["status"] == "verified_symbolic_orbit":
                row.update(period=report["proposal"]["period"],
                           start_step=report["proposal"]["start_step"],
                           parameter_stride=report["parameter_stride"],
                           certificate_index=len(successes))
                successes.append({"core": list(core), "certificate": report})
            if "palindromic_parameter" in report:
                row["palindromic_parameter"] = report["palindromic_parameter"]
            rows.append(row)
        summary = {"width": width, "tested": args.base**width, "counts": dict(counts)}
        summaries.append(summary)
        print(json.dumps(summary), flush=True)
    result = {"experiment": "fixed_boundary_core_enumeration", "base": args.base,
              "prefix": prefix, "suffix": suffix,
              "word": "prefix (b-1)^(k0+m) core 0^(k0+m) suffix",
              "minimum_run": args.minimum_run, "max_steps": args.max_steps,
              "summaries": summaries, "templates": rows, "certificates": successes,
              "note": "Core width is fixed, including leading and trailing zeros. "
                      "Successful templates have universal exact orbit certificates. "
                      "Failures only concern this parameter domain and search method. "
                      "The default boundary words are a published construction, not new."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
