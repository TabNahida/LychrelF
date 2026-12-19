"""Search short extreme-digit templates with three or four growing runs.

Every reversal is derived from coefficients; no scalar samples propose
transitions. Exact coefficient duplicates are removed before exploration.
Finite failure domains and budgets are retained without nonexistence claims.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys
from time import monotonic

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.polynomial_orbits import constant_drift_obstruction, explore_polynomial_orbit


def polynomial(base, prefix, gaps, suffix, first, run_count):
    terms = {0: 0}

    def fixed(word):
        nonlocal terms
        for digit in word:
            terms = {i: a*base for i, a in terms.items()}
            terms[0] = terms.get(0, 0) + digit

    fixed(prefix)
    for run in range(run_count):
        terms = {i+1: a for i, a in terms.items()}
        digit = first if run % 2 == 0 else base-1-first
        if digit:
            terms[1] = terms.get(1, 0) + 1
            terms[0] = terms.get(0, 0) - 1
        if run+1 < run_count:
            fixed((gaps[run],))
    fixed(suffix)
    return tuple(terms.get(i, 0) for i in range(run_count, -1, -1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=[2,4,6,10,14,20,24,26,36])
    parser.add_argument("--max-steps", type=int, default=24)
    parser.add_argument("--minimum-k", type=int, default=2)
    parser.add_argument("--output", type=Path, default=Path("results/multifront_polynomial_probe.json"))
    args = parser.parse_args()
    if any(b < 2 for b in args.bases) or args.max_steps < 1 or args.minimum_k < 1:
        parser.error("need bases >= 2 and positive step and parameter bounds")
    output = {"experiment": "exact_multifront_polynomial_search",
              "configuration": {**vars(args), "output": str(args.output)},
              "template": "U d_0^k c_0 d_1^k ... c_(r-2) d_(r-1)^k Z",
              "domain": "original k >= minimum-k; each report may impose a larger fixed lower bound",
              "prefixes": [[1], [1,0]], "suffixes": [[],[0],[1]],
              "run_counts": [3,4], "growing_digits": "alternating 0 and base-1, both orders",
              "gap_alphabet": "the distinct digits in {0,1,base-2,base-1}",
              "coefficient_duplicates_removed": True, "rows": [],
              "limitations": ["Only the stated short fixed blocks and equal run slopes are searched.",
                              "A universal palindrome report applies only above its reported parameter bound.",
                              "A finite exact prefix without closure does not prove a Lychrel family.",
                              "A higher-degree composition P(q^s) is a parameter resampling, not a new mechanism."]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    started = monotonic()
    for base in dict.fromkeys(args.bases):
        seen = set()
        counts, degree_counts, reasons, drift_counts = Counter(), Counter(), Counter(), Counter()
        proposed, successes, representatives, survivors = 0, [], {}, []
        for run_count in (3,4):
            for prefix, suffix, first, gaps in product(
                ((1,), (1,0)), ((), (0,), (1,)), (0,base-1),
                product(sorted({0,1,base-2,base-1}), repeat=run_count-1)
            ):
                proposed += 1
                values = polynomial(base, prefix, gaps, suffix, first, run_count)
                if values in seen:
                    continue
                seen.add(values)
                label = {"prefix": list(prefix), "suffix": list(suffix),
                         "first_growing_digit": first, "gaps": list(gaps),
                         "run_count": run_count, "coefficients": list(values)}
                report = explore_polynomial_orbit(base, values, max_steps=args.max_steps,
                                                  min_k=args.minimum_k)
                counts[report["status"]] += 1
                degree_counts[str(run_count)] += 1
                powers = [run_count-i for i, v in enumerate(values[:-1]) if v]
                stride = gcd(*powers)
                label["input_power_support_gcd"] = stride
                drift = None
                for phase in report["phases"]:
                    proof = constant_drift_obstruction(base, phase["coefficients"])
                    if proof["status"] == "verified_constant_drift_obstruction":
                        drift = {"first_obstructed_step": phase["step"], "proof": proof}
                        break
                if drift is not None:
                    drift_counts[f"degree{run_count}:{report['status']}"] += 1
                    if report["status"] == "verified_polynomial_family":
                        raise AssertionError("a closed cycle cannot enter a constant-drift cone")
                if report["status"] == "verified_polynomial_family":
                    successes.append({"template": label, "report": report})
                else:
                    if report["status"] == "no_return_within_limit" and drift is None:
                        survivors.append({"template": label, "report": report})
                    key = f"degree{run_count}:{report['status']}"
                    # One full trace per degree/status plus counts bounds output size.
                    if key not in representatives or report["transitions_derived"] > representatives[key]["report"]["transitions_derived"]:
                        representatives[key] = {"template": label, "report": report,
                                                "constant_drift_obstruction": drift}
                reasons[str(report["transitions_derived"])] += 1
        row = {"base": base, "raw_proposals": proposed, "unique_polynomials": len(seen),
               "degree_counts": dict(degree_counts), "status_counts": dict(counts),
               "constant_drift_counts_by_degree_and_outcome": dict(drift_counts),
               "transition_count_histogram": dict(reasons), "certificates": successes,
               "unobstructed_survivors": survivors,
               "representative_traces": representatives}
        output["rows"].append(row)
        output["elapsed_seconds"] = monotonic()-started
        args.output.write_text(json.dumps(output, indent=2)+"\n", encoding="utf-8")
        print(json.dumps({k:v for k,v in row.items() if k not in ("certificates","representative_traces")}), flush=True)


if __name__ == "__main__":
    main()
