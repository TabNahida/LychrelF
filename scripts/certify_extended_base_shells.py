"""Combine independently derived outer shells and exact returning cores.

Constructs full four-phase families in bases 50, 98, and 146. The direct
shell proof covers k>=1; polynomial certificates record their own more
conservative common-domain bounds. No novelty claim is made.
"""

from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from probe_outer_bases import scalar_criterion, verify_original_equations
from core_return_automaton import analyze_base
from lychrelf.polynomial_orbits import explore_polynomial_orbit


def digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert not value
    return result[::-1]


def value(word, base):
    result = 0
    for digit in word:
        assert 0 <= digit < base
        result = result*base+digit
    return result


def reverse_width(number, base, width):
    return value(digits(number, base, width)[::-1], base)


def numeric_reverse(number, base):
    result = 0
    while number:
        number, digit = divmod(number, base)
        result = result*base+digit
    return result


def evaluate(coefficients, q):
    result = Fraction(0)
    for coefficient in coefficients:
        result = result*q+Fraction(coefficient)
    assert result.denominator == 1
    return int(result)


def main():
    records = []
    direct_transitions = polynomial_checks = 0
    for base in (50, 98, 146):
        outer = scalar_criterion(base, retain_path=True)
        assert outer["outer_shell_exists"]
        prefix_width = outer["minimum_prefix_width"]
        u, v, p, t = verify_original_equations(base, outer["shortest_U_digits"])
        U, V, P, Q = (digits(n, base, width) for n, width in
                      ((u, prefix_width), (v, prefix_width-1), (p, prefix_width), (t, prefix_width)))
        assert U == outer["shortest_U_digits"]
        graph = analyze_base(base)
        witness = graph["shortest_core"]
        ell, w = witness["width"], int(witness["value"])
        assert digits(w, base, ell) == witness["digits_most_first"]

        # Recompute the four central values without importing any core-map helper.
        z = w+base*reverse_width(w, base, ell)+base-1-base**ell
        assert 0 <= z < base**(ell+1)
        f = z+1+reverse_width(z, base, ell+1)
        assert 0 <= f < base**(ell+1)
        y = f+base*reverse_width(f, base, ell+1)+base-1-base**(ell+1)
        assert 0 <= y < base**(ell+2)
        g = y+1+reverse_width(y, base, ell+2)
        assert 0 <= g < base**(ell+2)
        assert g == (base-1)*base**(ell+1)+base*w
        W, Z, F, Y, G = (digits(n, base, width) for n, width in
                         ((w, ell), (z, ell+1), (f, ell+1), (y, ell+2), (g, ell+2)))
        assert G == [base-1]+W+[0]

        def phases(k):
            return [U+[base-1]*k+W+[0]*k+V,
                    P+[0]*(k-1)+Z+[base-1]*(k-1)+Q,
                    U+[base-1]*k+F+[0]*k+V,
                    P+[0]*(k-1)+Y+[base-1]*(k-1)+Q,
                    U+[base-1]*(k+1)+W+[0]*(k+1)+V]

        endpoints = [(U[0], V[-1]), (P[0], Q[-1])]
        assert all(first != last for first, last in endpoints)
        for k in (1, 2, 3, 7, 25):
            words = phases(k)
            for before, after in zip(words, words[1:]):
                n = value(before, base)
                rev = numeric_reverse(n, base)
                assert n != rev and n+rev == value(after, base)
                direct_transitions += 1

        c = base**(prefix_width-1)
        large = base**prefix_width
        phase_coefficients = [((u+1)*base**ell*c, (w-base**ell)*c, v),
                              (p*base**ell*c, (z+1)*c, t-large),
                              ((u+1)*base**(ell+1)*c, (f-base**(ell+1))*c, v),
                              (p*base**(ell+1)*c, (y+1)*c, t-large)]
        report = explore_polynomial_orbit(base, phase_coefficients[0], max_steps=4, min_k=1)
        assert report["status"] == "verified_polynomial_family"
        assert report["cycle"] == {"start_step": 0, "return_step": 4,
                                   "period": 4, "parameter_growth": 1}
        assert report["parameter_origin_shift"] == 0
        for expected, phase in zip(phase_coefficients, report["phases"]):
            assert tuple(map(Fraction, phase["coefficients"])) == expected
        for extra in (0, 1):
            k = report["minimum_original_parameter"]+extra
            words = phases(k)
            for index, phase in enumerate(report["phases"]):
                n = value(words[index], base)
                rev = numeric_reverse(n, base)
                assert n == evaluate(phase["coefficients"], base**k)
                assert n != rev
                assert rev == evaluate(phase["reverse_coefficients"], base**k)
                assert n+rev == value(words[index+1], base)
                assert n+rev == evaluate(phase["successor_coefficients"], base**k)
                polynomial_checks += 1
        seed = phases(1)[0]
        records.append({
            "base": base, "outer_prefix_width": prefix_width, "core_width": ell,
            "minimum_shell_parameter_from_direct_proof": 1,
            "outer_scalar_certificate": outer,
            "outer_digits_most_first": {"U": U, "V": V, "P": P, "Q": Q},
            "outer_values": dict(zip(("u", "v", "p", "t"), map(str, (u, v, p, t)))),
            "outer_original_equations_verified": True,
            "core_graph_summary": {key: graph[key] for key in (
                "reachable_state_count", "edge_count", "coaccessible_state_count", "minimum_core_width")},
            "core_accepting_path": witness,
            "central_digits_most_first": {"W": W, "Z": Z, "F_W": F, "Y": Y, "final_core": G},
            "core_equations_and_all_width_constraints_verified": True,
            "nonpalindrome_endpoint_pairs": {"even_phases": list(endpoints[0]), "odd_phases": list(endpoints[1])},
            "direct_scalar_checked_parameters": [1, 2, 3, 7, 25],
            "phase_words_at_k_1": phases(1),
            "seed_k_1": {"digits_most_first": seed, "digit_count": len(seed), "decimal_value": str(value(seed, base))},
            "exact_phase_coefficients": [[str(v) for v in coefficients] for coefficients in phase_coefficients],
            "polynomial_certificate": report,
            "scope": "The complete infinite shell family for every integer k>=1 in this base.",
        })
    result = {"status": "three_extended_base_four_phase_families_certified",
              "proof_document": "docs/extended-base-shell-families.md", "novelty_claimed": False,
              "bases": [50, 98, 146], "ordinary_digit_transitions_checked": direct_transitions,
              "additional_polynomial_phase_checks": polynomial_checks,
              "records": records,
              "limitations": ["These constructions use the specified outer/core architecture.",
                              "The polynomial API's sufficient parameter bounds are more conservative than the k>=1 direct word proof.",
                              "No statement about decimal Lychrel existence or global minimality is made."]}
    target = ROOT/"results/extended_base_shell_families.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "ordinary_digit_transitions_checked": direct_transitions,
                      "additional_polynomial_phase_checks": polynomial_checks,
                      "families": [{"base": r["base"], "outer_width": r["outer_prefix_width"],
                                    "core_width": r["core_width"], "seed_digits": r["seed_k_1"]["digit_count"],
                                    "polynomial_minimum_k": r["polynomial_certificate"]["minimum_original_parameter"]}
                                   for r in records]}))


if __name__ == "__main__":
    main()
