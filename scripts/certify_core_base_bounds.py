"""Certify the finite constants and audit the all-width base-size theorem."""

from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.core_base_bounds import (
    maximum_possible_core_base, minimum_width_from_base_size, strict_core_base_bound,
)
from parametric_core_bases import check_word


def q(x, y):
    return 4*x*x - 2*x*y + 4*y*y


def pair(value):
    value = F(value)
    return [value.numerator, value.denominator]


def coefficients(state):
    a, c, den = state["low_digit"]
    g, e, den_t = state["high_image_digit"]
    return F(a, den), F(c, den), F(g, den_t), F(e, den_t)


def constants(old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    K = -3*hnl + 4*hr + 2*cnl + 2*cr + 2*dnl + enl + er
    J = hnl + 2*dnl - 2*dr + enl + er
    C = 3*hl - 4*hnr - 2*cl - 2*cnr - 2*dl - el - enr
    D = -2*hl - 4*dl + 4*dnr - 2*el - 2*enr
    return K, J, C, D


def denominator_exponent(value):
    value = F(value)
    den = value.denominator
    assert value and den & (den - 1) == 0
    return den.bit_length() - 1


def translation_certificate():
    rows, grouped = [], defaultdict(lambda: [F(0), F(0)])
    for bits in product((0, 1), repeat=8):
        h, j, cl, cnr, dl, el, enr, dnr = bits
        C = 3*h - 4*j - 2*cl - 2*cnr - 2*dl - el - enr
        D = -2*h - 4*dl + 4*dnr - 2*el - 2*enr
        norm_squared = q(F(C, 4), F(D, 4))
        even_offset = F(C, 4) + h - j
        rows.append({"bits": bits, "C": C, "D": D,
                     "Q_translation": pair(norm_squared), "even_center_offset": pair(even_offset)})
        grouped[(h, j)][0] = max(grouped[(h, j)][0], norm_squared)
        grouped[(h, j)][1] = max(grouped[(h, j)][1], abs(even_offset))
    assert max(F(*row["Q_translation"]) for row in rows) == 40
    assert max(abs(F(*row["even_center_offset"])) for row in rows) == 4
    return {"bit_order": ["h_L", "h_R_next", "c_L", "c_R_next", "d_L", "e_L", "e_R_next", "d_R_next"],
            "assignments": rows,
            "maxima_by_h_L_h_R_next": [{"h_L": h, "h_R_next": j,
                 "max_Q_translation": pair(values[0]), "max_abs_even_center_offset": pair(values[1])}
                 for (h, j), values in sorted(grouped.items())]}


def quadratic_identities():
    # Each tuple is the exact coefficient vector of x^2, xy, y^2.
    def square(a, b):
        return [a*a, 2*a*b, b*b]

    def product_form(a, b, c, d):
        return [a*c, a*d + b*c, b*d]

    def combine(*terms):
        return [sum(scale*values[i] for scale, values in terms) for i in range(3)]

    A = (F(-3, 4), F(-1, 2), F(1, 2), F(-1))
    conserved = combine((4, square(*A[:2])), (-2, product_form(*A)), (4, square(*A[2:])))
    assert conserved == [4, -2, 4]
    odd = combine((1, [4, -2, 4]), (F(-1, 4), square(-1, 4)))
    even = combine((1, [4, -2, 4]), (-1, square(F(-7, 4), F(-1, 2))))
    assert odd == [F(15, 4), 0, 0]
    assert even == [F(15, 16), F(-15, 4), F(15, 4)]
    initial_q = [q(0, -1), q(F(1, 2), -1), q(F(1, 2), 0)]
    assert initial_q == [4, 6, 1] and max(initial_q) < F(25, 4)
    assert 40 < F(169, 4)
    return {"identity_count": 3, "Q_A_coefficients": list(map(pair, conserved)),
            "odd_dual_remainder_coefficients": list(map(pair, odd)),
            "even_dual_remainder_coefficients": list(map(pair, even)),
            "initial_Q_values": list(map(pair, initial_q)),
            "rational_norm_bounds": {"initial_strict": [5, 2], "per_step_strict": [13, 2]}}


def audit_path(row, index):
    base = row["base_domain"]["minimum_base"]
    assert base == row["base_domain"]["maximum_base"]
    path = row["symbolic_state_path"]
    skip = next(i for i, state in enumerate(path) if coefficients(state)[0])
    for state in path[:skip]:
        assert coefficients(state) == (0, 0, 1, -1)
        assert state["carries"] == [0, 1, 1, 0, 0, 1, 1, 0]
    active = path[skip:]
    initial = coefficients(active[0])
    assert initial in ((F(1, 2), 0, 1, -1), (F(1, 4), F(1, 2), F(1, 2), -1),
                       (F(1, 4), F(1, 2), F(1, 2), 0))
    s0 = denominator_exponent(initial[0])
    prefix_records = []
    for d, state in enumerate(active):
        alpha, beta, gamma, delta = coefficients(state)
        s = s0 + 2*d
        assert denominator_exponent(alpha) == s
        assert (gamma * 2**(s-1)).denominator == 1
        assert q(beta, delta) < F((5 + 13*d)**2, 4)
        prefix_records.append({"depth": d, "base_coefficient_denominator_exponent": s,
                               "intercept_Q": pair(q(beta, delta))})
        if d:
            pa, pb, pg, pd = coefficients(active[d-1])
            K, J, C, D = constants(active[d-1]["carries"], state["carries"])
            assert (alpha, beta, gamma, delta) == ((-3*pa - 2*pg + K)/4,
                (-3*pb - 2*pd + C)/4, (2*pa - 4*pg + 2*J)/4, (2*pb - 4*pd + D)/4)
    reduced_width = row["width"] - 2*skip
    if row["center_parity"] == "odd":
        assert reduced_width == 2*(len(active)-1) + 1
        d = len(active)-1
        a, c, g, e = coefficients(active[-1])
        _, _, _, _, el, er, hl, hr = active[-1]["carries"]
        coefficient, intercept = 4*g - a - 2*er - hr, 4*e - c + 2*el + hl
        exponent = s0 + 2*d
        assert abs(intercept) < 13*d + 8
    else:
        assert reduced_width == 2*(len(active)-1) and len(active) >= 2
        d = len(active)-2
        a, c, _, _ = coefficients(active[-2])
        aa, cc, _, _ = coefficients(active[-1])
        hl, hr = active[-2]["carries"][-2:]
        hnl, hnr = active[-1]["carries"][-2:]
        coefficient, intercept = aa - a - hnl + hr, cc - c + hl - hnr
        exponent = s0 + 2*(d+1)
        assert abs(intercept) < F(13*(d+1), 2)
    assert denominator_exponent(coefficient) == exponent
    assert coefficient*base + intercept == 0
    assert base < strict_core_base_bound(reduced_width) <= strict_core_base_bound(row["width"])
    witness = row["integer_witness"]["digits_most_first"]
    check_word(base, witness)
    return {"path_index": index, "base": base, "width": row["width"],
            "leading_Z_steps_removed": skip, "reduced_width": reduced_width,
            "center_parity": row["center_parity"], "prefixes": prefix_records,
            "center_base_coefficient": pair(coefficient), "center_intercept": pair(intercept),
            "center_denominator_exponent": exponent,
            "strict_base_bound": strict_core_base_bound(reduced_width)}


def main():
    source = ROOT / "results/parametric_core_bases_width11.json"
    data = json.loads(source.read_text())
    paths = [audit_path(row, i) for i, row in enumerate(data["accepting_paths"])]
    saved = json.loads((ROOT / "results/run_core_lifts.json").read_text())["source_chains"]
    controls = []
    for i, row in enumerate(saved):
        base, width = row["base"], len(row["chain"][0])
        assert base <= maximum_possible_core_base(width)
        assert minimum_width_from_base_size(base) <= width
        check_word(base, row["chain"][0])
        controls.append({"source_index": i, "base": base, "width": width,
                         "size_lower_bound": minimum_width_from_base_size(base)})
    source_names = ("lychrelf/core_base_bounds.py", "scripts/certify_core_base_bounds.py",
                    "scripts/parametric_core_bases.py", "scripts/probe_core_base_arithmetic.py",
                    "results/parametric_core_bases_width11.json", "results/run_core_lifts.json",
                    "docs/parametric-core-base-classification.md", "docs/core-base-arithmetic.md")
    report = {"status": "explicit_all_width_core_base_bound_certified", "novelty_claimed": False,
              "proof_document": "docs/quantitative-core-base-bounds.md",
              "theorem": {"odd_width": "b < (13n+3)*2^n", "even_width": "b < 13n*2^n",
                          "scope": "Every exact four-half-step returning core of width n>=1; this is not a bound on arbitrary Lychrel seeds or other architectures."},
              "sources_sha256": {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in source_names},
              "quadratic_identities": quadratic_identities(), "translation_certificate": translation_certificate(),
              "saved_accepting_paths": paths, "saved_core_controls": controls,
              "width_table": [{"width": n, "strict_bound": strict_core_base_bound(n),
                               "largest_admissible_base_below_bound": maximum_possible_core_base(n)} for n in range(1, 21)],
              "large_base_examples": [{"base": str(b), "necessary_width": minimum_width_from_base_size(b)}
                                      for b in (10**6+2, 10**12+2, 2**64+2, 2**256+2)],
              "limits": ["Passing either necessary condition does not imply a core exists.",
                         "No infinite set of accepting bases is proved.",
                         "The full affine carry recurrence has no asserted quadratic invariant.",
                         "Saved paths and samples audit the proof; its scope follows from dyadic noncancellation and the norm estimates."]}
    (ROOT / "results/quantitative_core_base_bounds.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"saved_paths": len(paths), "saved_core_controls": len(controls),
                      "translation_assignments": 256, "large_base_examples": report["large_base_examples"]}))


if __name__ == "__main__":
    main()
