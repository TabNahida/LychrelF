"""Search affine shell templates, certifying every accepted symbolic edge.

The starting family is 10 (b-1)^k W 0^(k+1), k = minimum_k + m.
The core W is enumerated directly; no long scalar trajectory is fitted.
Samples propose edges, and exact rational polynomial identities prove them.
"""

import argparse
from collections import Counter
from itertools import product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.core import int_from_digits
from lychrelf.proofs import certify_seed
from lychrelf.symbolic_orbits import explore_affine_orbit


def shell_phase(base, core, minimum_k):
    """Merge adjacent equal runs while retaining the affine shell parameter."""
    runs = [(1, 1, 0), (0, 1, 0), (base - 1, minimum_k, 1)]
    runs += [(digit, 1, 0) for digit in core]
    runs += [(0, minimum_k + 1, 1)]
    merged = []
    for digit, length, slope in runs:
        if merged and merged[-1][0] == digit:
            previous = merged[-1]
            merged[-1] = (digit, previous[1] + length, previous[2] + slope)
        else:
            merged.append((digit, length, slope))
    return {"phase": 0, "digits_most_first": [d for d, _, _ in merged],
            "initial_lengths": [n for _, n, _ in merged],
            "growth_per_cycle": [s for _, _, s in merged]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=list(range(2, 17)))
    parser.add_argument("--minimum-k", type=int, default=3)
    parser.add_argument("--core-lengths", type=int, nargs="+", default=[2, 3, 4])
    parser.add_argument("--max-steps", type=int, default=64)
    parser.add_argument("--output", type=Path,
                        default=Path("results/symbolic_shell_search.json"))
    args = parser.parse_args()
    if (args.minimum_k < 2 or args.max_steps < 1 or
            any(base < 2 for base in args.bases) or
            any(length < 1 for length in args.core_lengths)):
        parser.error("need bases >= 2, minimum k >= 2, positive lengths and steps")
    rows, summaries, certificates = [], [], []
    for base in dict.fromkeys(args.bases):
        alphabet = sorted({0, 1, base - 2, base - 1})
        counts = Counter()
        longest = None
        for width in dict.fromkeys(args.core_lengths):
            for core in product(alphabet, repeat=width):
                # Avoid absorbing the core boundary into either growing run.
                if core[0] == base - 1 or core[-1] == 0:
                    continue
                initial = shell_phase(base, core, args.minimum_k)
                report = explore_affine_orbit(base, initial, args.max_steps)
                status = report["status"]
                reason = ("verified_symbolic_orbit" if status == "verified_symbolic_orbit"
                          else report["reason"])
                counts[reason] += 1
                row = {"base": base, "core": list(core), "status": status,
                       "reason": reason, "steps_verified": report["steps_verified"]}
                if "palindromic_parameter" in report:
                    row["palindromic_parameter"] = report["palindromic_parameter"]
                if status == "verified_symbolic_orbit":
                    row.update(start_step=report["proposal"]["start_step"],
                               period=report["proposal"]["period"],
                               parameter_stride=report["parameter_stride"])
                    word = tuple(d for d, n in zip(initial["digits_most_first"],
                                                  initial["initial_lengths"])
                                 for _ in range(n))
                    seed = int_from_digits(word[::-1], base)
                    seed_certificate = certify_seed(seed, base, report["proposal"])
                    if seed_certificate["status"] != "proved_by_symbolic_family":
                        raise AssertionError("symbolic orbit did not certify its m=0 seed")
                    row["seed_decimal_at_parameter_zero"] = seed
                    row["certificate_index"] = len(certificates)
                    certificates.append({"base": base, "core": list(core),
                                         "orbit_certificate": report,
                                         "parameter_zero_seed_certificate": seed_certificate})
                elif longest is None or report["steps_verified"] > longest["report"]["steps_verified"]:
                    longest = {"base": base, "core": list(core), "report": report}
                rows.append(row)
        summaries.append({"base": base, "alphabet": alphabet,
                          "counts": dict(counts), "total": sum(counts.values()),
                          "longest_uncertified_trace": longest})
        print(json.dumps({"base": base, "counts": dict(counts)}), flush=True)
    result = {
        "experiment": "direct_affine_shell_search",
        "template_most_first": "10 (b-1)^k W 0^(k+1)",
        "parameter_domain": "k = minimum_k + m; integer m >= 0",
        "minimum_k": args.minimum_k,
        "core_lengths": list(dict.fromkeys(args.core_lengths)),
        "core_alphabet": "sorted set {0,1,b-2,b-1}",
        "core_restrictions": "first digit != b-1; last digit != 0; fixed width",
        "max_symbolic_steps": args.max_steps,
        "summaries": summaries, "templates": rows, "certificates": certificates,
        "note": "Every accepted edge is a universal exact polynomial identity. "
                "A search rejection is not a nonexistence result. A reported "
                "palindromic parameter refutes the whole starting template, "
                "not necessarily its parameter-zero seed. Only the recorded "
                "alphabet, widths, and parameter origin were searched. "
                "No mathematical novelty is claimed.",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
