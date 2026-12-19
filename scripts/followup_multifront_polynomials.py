"""Extend only multifront candidates not excluded by constant drift."""

import argparse
from collections import Counter
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.polynomial_orbits import constant_drift_obstruction, explore_polynomial_orbit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-steps", type=int, default=128)
    parser.add_argument("--input", type=Path, default=Path("results/multifront_polynomial_probe.json"))
    parser.add_argument("--output", type=Path, default=Path("results/multifront_polynomial_followup.json"))
    args = parser.parse_args()
    source = json.loads(args.input.read_text())
    if args.max_steps <= source["configuration"]["max_steps"]:
        parser.error("follow-up step bound must exceed the original bound")
    rows = []
    for row in source["rows"]:
        results, counts = [], Counter()
        for item in row["unobstructed_survivors"]:
            old = item["report"]
            report = explore_polynomial_orbit(row["base"], old["input_coefficients"],
                                              max_steps=args.max_steps,
                                              min_k=old["input_minimum_parameter"])
            drift = None
            for phase in report["phases"]:
                proof = constant_drift_obstruction(row["base"], phase["coefficients"])
                if proof["status"] == "verified_constant_drift_obstruction":
                    drift = {"first_obstructed_step": phase["step"], "proof": proof}
                    break
            outcome = ("no_scaled_return_by_constant_drift" if drift is not None
                       and report["status"] == "no_return_within_limit" else report["status"])
            counts[outcome] += 1
            results.append({"template": item["template"], "outcome": outcome,
                            "constant_drift_obstruction": drift, "report": report})
        rows.append({"base": row["base"], "candidates": len(results),
                     "outcome_counts": dict(counts), "results": results})
        print(json.dumps({k:v for k,v in rows[-1].items() if k != "results"}), flush=True)
    output = {"experiment": "unobstructed_multifront_followup", "source": str(args.input),
              "max_steps": args.max_steps, "rows": rows,
              "limitations": ["A common parameter domain can increase in a longer finite derivation.",
                              "Drift excludes finite scaled coefficient returns, not Lychrel numbers.",
                              "Remaining finite prefixes have no infinite avoidance certificate."]}
    args.output.write_text(json.dumps(output, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
