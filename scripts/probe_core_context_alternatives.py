"""Preserve a deferred carry-translation estimate from context research.

This finite upper bound does not establish a base-versus-width theorem.
The bits are enumerated independently, ignoring transition feasibility.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    records = []
    for bits in product((0, 1), repeat=8):
        hL, hR_next, cL, cR_next, dL, eL, eR_next, dR_next = bits
        C = 3*hL - 4*hR_next - 2*cL - 2*cR_next - 2*dL - eL - eR_next
        D = -2*hL - 4*dL + 4*dR_next - 2*eL - 2*eR_next
        bound = Fraction(4*C*C - 2*C*D + 4*D*D, 16)
        records.append((bound, bits, C, D))
    maximum = max(row[0] for row in records)
    assert maximum == 40
    sources = ("scripts/probe_core_context_alternatives.py",
               "docs/parametric-core-base-classification.md")
    report = {"status": "finite_estimate_only_no_base_width_theorem",
              "formula_source": "docs/parametric-core-base-classification.md equations (8)-(9)",
              "independent_bit_order": ["h_L", "h_R_next", "c_L", "c_R_next", "d_L", "e_L", "e_R_next", "d_R_next"],
              "bit_assignments": len(records), "quadratic_form": "Q(x,y)=4x^2-2xy+4y^2",
              "maximum_Q_of_translation": str(maximum),
              "maximizers": [{"bits": bits, "C": C, "D": D} for q, bits, C, D in records if q == maximum],
              "sources_sha256": {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in sources},
              "limits": ["Bits are independent, so this is an upper bound for feasible carry transitions.",
                         "Q is preserved by the linear part, not by full affine transitions.",
                         "No center-denominator lower bound or resulting quantitative accepting-base bound was proved here.",
                         "Work shifted to the fixed-context construction because it produced an exact closure theorem."]}
    (ROOT / "results/core_context_exploration.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "bit_assignments", "maximum_Q_of_translation")}))


if __name__ == "__main__":
    main()
