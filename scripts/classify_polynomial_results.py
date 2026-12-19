"""Re-certify polynomial hits and compare their tails with known controls."""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.polynomial_orbits import explore_polynomial_orbit


def base_exponent(value, base):
    """Signed integer e when the positive rational value is base**e."""
    if value <= 0:
        return None
    if value == 1:
        return 0
    sign = 1 if value > 1 else -1
    if sign < 0:
        value = 1/value
    if value.denominator != 1:
        return None
    remaining, exponent = value.numerator, 0
    while remaining > 1 and remaining % base == 0:
        remaining //= base
        exponent += 1
    return sign*exponent if remaining == 1 else None


def witness(reference, candidate):
    """Compare already re-derived cycles by q_ref=base**offset*q_cand**stride."""
    base = candidate["base"]
    if reference["base"] != base or candidate["degree"] % reference["degree"]:
        return None
    stride = candidate["degree"] // reference["degree"]
    rc, cc = reference["cycle"], candidate["cycle"]
    rp, cp = rc["period"], cc["period"]
    if cp % rp or (cp//rp)*rc["parameter_growth"] != stride*cc["parameter_growth"]:
        return None
    ref = reference["phases"][rc["start_step"]:rc["return_step"]]
    cand = candidate["phases"][cc["start_step"]:cc["return_step"]]
    degree = reference["degree"]
    for rotation in range(rp):
        ratio = Fraction(cand[0]["coefficients"][0])/Fraction(ref[rotation]["coefficients"][0])
        exponent = base_exponent(ratio, base)
        if exponent is None or exponent % degree:
            continue
        offset = exponent//degree
        matching = True
        for j, phase in enumerate(cand):
            wrap, index = divmod(j+rotation, rp)
            shift = offset+wrap*rc["parameter_growth"]
            expected = [Fraction(0)]*(candidate["degree"]+1)
            for i, coefficient in enumerate(ref[index]["coefficients"]):
                power = degree-i
                expected[candidate["degree"]-stride*power] = Fraction(coefficient)*Fraction(base)**(shift*power)
            if tuple(map(Fraction, phase["coefficients"])) != tuple(expected):
                matching = False
                break
        if matching:
            required = -((offset-reference["minimum_parameter"])//stride)
            lower = max(candidate["minimum_parameter"], required, 0)
            return {"reference_phase_rotation": rotation, "parameter_stride": stride,
                    "parameter_offset": offset, "minimum_candidate_common_parameter": lower,
                    "candidate_symbolic_prefix_steps": cc["start_step"],
                    "identity": "candidate_cycle[j](q) = reference_cycle[(j+r) mod p](base**(offset+floor((j+r)/p)*reference_growth)*q**stride)",
                    "all_cycle_coefficient_equalities_checked": len(cand),
                    "reference_cycles_per_candidate_cycle": cp//rp}
    return None


def recertify(saved):
    report = explore_polynomial_orbit(saved["base"], saved["input_coefficients"],
                                      max_steps=saved["requested_max_steps"],
                                      min_k=saved["input_minimum_parameter"])
    if report["status"] != "verified_polynomial_family":
        raise AssertionError("saved family failed independent re-derivation")
    for key in ("cycle", "minimum_parameter", "minimum_original_parameter", "parameter_origin_shift"):
        if report[key] != saved[key]:
            raise AssertionError("saved family metadata differs from re-derivation")
    if len(report["phases"]) != len(saved["phases"]):
        raise AssertionError("saved family has a different number of phases")
    for a, b in zip(report["phases"], saved["phases"]):
        if a["coefficients"] != b["coefficients"]:
            raise AssertionError("saved phase coefficients differ from re-derivation")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/multifront_polynomial_probe.json"))
    parser.add_argument("--output", type=Path, default=Path("results/multifront_polynomial_alignment.json"))
    args = parser.parse_args()
    controls = json.loads(Path("results/coefficient_controls.json").read_text())["reports"]
    references = [(r["case"], recertify(r)) for r in controls]
    source = json.loads(args.input.read_text())
    rows = []
    for row in source["rows"]:
        for hit in row["certificates"]:
            candidate = recertify(hit["report"])
            matches = []
            for name, reference in references:
                match = witness(reference, candidate)
                if match is not None:
                    matches.append({"reference_case": name, **match})
            rows.append({"base": row["base"], "template": hit["template"], "matches": matches})
    result = {"experiment": "exact_polynomial_tail_alignment", "source": str(args.input),
              "reports": rows, "all_inputs_recertified": True,
              "note": "A match proves the stated tail identity on its domain. An absent match "
                      "would not prove numerical orbit disjointness or mathematical novelty."}
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"certified_hits": len(rows), "hits_matching_known_tails": sum(bool(r["matches"]) for r in rows),
                      "matches": [{"base":r["base"], "matches":r["matches"]} for r in rows]}))


if __name__ == "__main__":
    main()
