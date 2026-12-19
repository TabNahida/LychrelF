"""Recover known cycles using coefficient reversals, without word fitting."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.coefficient_orbits import explore_coefficient_orbit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("results/coefficient_controls.json"))
    args = parser.parse_args()
    cases = []
    for exponent in range(1, 7):
        base = 2**exponent
        cases.append((f"power_of_two_base_{base}", base,
                      ((base + 1)*base**3, -(base + 1)*base, 0)))
    examples = json.loads(Path("results/known_examples.json").read_text())["known_examples"]
    for example in examples:
        if example["base"] in (11, 17, 26):
            polynomial = {t["power"]: Fraction(t["coefficient"])
                          for t in example["certificate"]["phase_checks"][0]["polynomial"]}
            cases.append((f"reference_base_{example['base']}", example["base"],
                          tuple(polynomial.get(i, Fraction(0)) for i in (2, 1, 0))))
    cases.append(("binary_parameterized_prefix", 2, (1, -5, 1)))
    reports = [{"case": name, **explore_coefficient_orbit(base, values, max_steps=20)}
               for name, base, values in cases]
    if any(r["status"] != "verified_coefficient_family" for r in reports):
        raise AssertionError("a control failed to recover its coefficient cycle")
    output = {"experiment": "exact_coefficient_control_recovery", "reports": reports,
              "note": "Initial polynomials alone are used; each reversal is derived exactly. "
                      "The common parameter bounds are sufficient, not optimal. "
                      "These are known families and a known-tail prefix, not novelty claims."}
    args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps([{k: r[k] for k in ("case", "base", "period", "minimum_original_parameter")}
                      for r in reports]))


if __name__ == "__main__":
    main()
