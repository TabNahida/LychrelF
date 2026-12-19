"""Search nonconstant three-digit interiors selected by necessary cycles."""

from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.periodic_bulk import joint_endpoint_bulk_graph, is_constant_state
from lychrelf.periodic_polynomial_orbits import explore_periodic_polynomial
from probe_periodic_polynomials import template, evaluate, reverse


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


def value(digits, base):
    result = 0
    for digit in digits:
        result = base*result+digit
    return result


def main():
    source = ROOT/"results/periodic_bulk_analysis.json"
    data = json.loads(source.read_text())
    rows, certificates, summaries = [], [], []
    scalar_checks = input_checks = 0
    for graph in data["three_digit_graphs"]:
        base = graph["base"]
        joint = joint_endpoint_bulk_graph(base, map(freeze, graph["recurrent_edges"]))
        selected = [(state, ends) for state, ends in joint["recurrent_states"]
                    if not is_constant_state(state)
                    and ends[0] in (0, 1) and ends[1] in (1, base-1)]
        counts, seen = Counter(), set()
        for (low, high), (trailing, leading) in selected:
            # One fixed digit at each end determines these radial alignments.
            left_digits = high[1:]+high[:1]
            right_digits = low[:1]+low[:0:-1]
            left, right = value(left_digits, base), value(right_digits, base)
            for middle in sorted({0, 1, base-2, base-1}):
                coefficients = template(base, 3, leading, left, middle, right, trailing)
                if coefficients in seen:
                    continue
                seen.add(coefficients)
                assert evaluate(coefficients, base**6) == value(
                    (leading,)+left_digits*2+(middle,)+right_digits*2+(trailing,), base)
                input_checks += 1
                report = explore_periodic_polynomial(base, coefficients, word_width=3,
                                                     max_steps=32, min_k=1)
                counts[report["status"]] += 1
                row = {"base": base, "template": [leading, list(left_digits), middle, list(right_digits), trailing],
                       "coefficients": list(map(str, coefficients)), "status": report["status"],
                       "transitions": report["transitions_derived"],
                       "minimum_original_parameter": report["minimum_original_parameter"]}
                q = base**(3*report["minimum_parameter"])
                for phase in report["phases"]:
                    original = evaluate(phase["coefficients"], q)
                    reversed_value = evaluate(phase["reverse_coefficients"], q)
                    assert reverse(original, base) == reversed_value
                    assert original+reversed_value == evaluate(phase["successor_coefficients"], q)
                    scalar_checks += 1
                if report["cycle"]:
                    row["certificate_index"] = len(certificates)
                    certificates.append(report)
                rows.append(row)
        summary = {"base": base, "joint_recurrent_states": len(joint["recurrent_states"]),
                   "joint_recurrent_edges": len(joint["recurrent_edges"]),
                   "selected_boundary_bulk_states": len(selected),
                   "distinct_templates": len(seen), "outcomes": dict(counts)}
        summaries.append(summary)
        print(json.dumps(summary), flush=True)
    result = {"experiment": "three_digit_nonconstant_recurrent_bulk_probe",
              "bulk_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
              "proof_document": "docs/periodic-bulk-dynamics.md", "max_steps": 32,
              "rows": rows, "certificates": certificates, "summaries": summaries,
              "literal_input_word_checks": input_checks, "scalar_phase_reversal_checks": scalar_checks,
              "scope": "Finite one-digit-boundary templates starting in nonconstant recurrent joint bulk states. Rejecting a bulk state excludes recurrence there, not eventual entry into another recurrent state."}
    target = ROOT/"results/three_digit_interior_probe.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"templates": len(rows), "certificates": len(certificates),
                      "scalar_checks": scalar_checks}), flush=True)


if __name__ == "__main__":
    main()
