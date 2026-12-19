"""Certify six newly found four-phase families from exact core witnesses.

The word proof holds for every k >= 1. The independent polynomial engine
has its own sufficient bound, which is retained without conflating it
with the stronger word domain. No literature novelty is claimed.
"""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

from certify_extended_base_shells import digits, evaluate, numeric_reverse, reverse_width, value
from certify_base1286_shell import portable_integers
from probe_outer_bases import arithmetic_criterion, scalar_criterion, verify_original_equations
from lychrelf.core import reverse_add
from lychrelf.polynomial_orbits import explore_polynomial_orbit


def certify(row):
    base = row["base"]
    W = row["core"]["digits_most_first"]
    ell, w = len(W), value(W, base)
    outer = scalar_criterion(base, retain_path=True)
    arithmetic = arithmetic_criterion(base)
    assert outer["outer_shell_exists"] and arithmetic["outer_shell_exists"]
    a = outer["minimum_prefix_width"]
    assert a == arithmetic["minimum_prefix_width"]
    u, v, p, t = verify_original_equations(base, outer["shortest_U_digits"])
    U, V, P, Q = (digits(n, base, width) for n, width in
                  ((u, a), (v, a-1), (p, a), (t, a)))

    z = w + base*reverse_width(w, base, ell) + base-1 - base**ell
    assert 0 <= z < base**(ell+1)
    f = z + 1 + reverse_width(z, base, ell+1)
    assert 0 <= f < base**(ell+1)
    y = f + base*reverse_width(f, base, ell+1) + base-1 - base**(ell+1)
    assert 0 <= y < base**(ell+2)
    g = y + 1 + reverse_width(y, base, ell+2)
    assert 0 <= g < base**(ell+2)
    assert g == (base-1)*base**(ell+1) + base*w
    Z, F, Y, G = (digits(n, base, width) for n, width in
                  ((z, ell+1), (f, ell+1), (y, ell+2), (g, ell+2)))
    assert G == [base-1] + W + [0]

    def phases(k):
        return [U+[base-1]*k+W+[0]*k+V,
                P+[0]*(k-1)+Z+[base-1]*(k-1)+Q,
                U+[base-1]*k+F+[0]*k+V,
                P+[0]*(k-1)+Y+[base-1]*(k-1)+Q,
                U+[base-1]*(k+1)+W+[0]*(k+1)+V]

    endpoints = [(U[0], V[-1]), (P[0], Q[-1])]
    assert endpoints == [(1, base-3), (base-1, base-2)]
    assert all(first != last for first, last in endpoints)
    direct_checks = 0
    parameters = [1, 2, 3, 7, 25]
    for k in parameters:
        words = phases(k)
        for before, after in zip(words, words[1:]):
            n = value(before, base)
            rev = numeric_reverse(n, base)
            assert n != rev and n+rev == value(after, base)
            direct_checks += 1

    c, large = base**(a-1), base**a
    coefficients = [((u+1)*base**ell*c, (w-base**ell)*c, v),
                    (p*base**ell*c, (z+1)*c, t-large),
                    ((u+1)*base**(ell+1)*c, (f-base**(ell+1))*c, v),
                    (p*base**(ell+1)*c, (y+1)*c, t-large)]
    polynomial = explore_polynomial_orbit(base, coefficients[0], max_steps=4, min_k=1)
    assert polynomial["status"] == "verified_polynomial_family"
    assert polynomial["cycle"] == {"start_step": 0, "return_step": 4,
                                    "period": 4, "parameter_growth": 1}
    assert polynomial["parameter_origin_shift"] == 0
    assert [tuple(map(Fraction, phase["coefficients"])) for phase in polynomial["phases"]] == coefficients
    polynomial_checks = 0
    for offset in (0, 1):
        k = polynomial["minimum_original_parameter"] + offset
        words = phases(k)
        for i, phase in enumerate(polynomial["phases"]):
            n = value(words[i], base)
            rev = numeric_reverse(n, base)
            assert n == evaluate(phase["coefficients"], base**k)
            assert rev == evaluate(phase["reverse_coefficients"], base**k)
            assert n != rev and n+rev == value(words[i+1], base)
            assert n+rev == evaluate(phase["successor_coefficients"], base**k)
            polynomial_checks += 1
    for before, after in zip(phases(1), phases(1)[1:]):
        assert list(reverse_add(before[::-1], base).result) == after[::-1]
    seed = phases(1)[0]
    return {
        "base": base, "outer_prefix_width": a, "core_width": ell,
        "minimum_shell_parameter_from_word_proof": 1,
        "outer_arithmetic_certificate": arithmetic, "outer_scalar_certificate": outer,
        "outer_digits_most_first": dict(zip(("U", "V", "P", "Q"), (U, V, P, Q))),
        "outer_values": dict(zip(("u", "v", "p", "t"), map(str, (u, v, p, t)))),
        "outer_original_equations_verified": True,
        "core_accepting_witness": row["core"],
        "minimum_core_width_certified": row["minimum_core_width_certified"],
        "central_digits_most_first": dict(zip(("W", "Z", "F_W", "Y", "final_core"), (W, Z, F, Y, G))),
        "core_equations_and_widths_verified": True,
        "nonpalindrome_endpoint_pairs": {"even_phases": endpoints[0], "odd_phases": endpoints[1]},
        "phase_words_at_k_1": phases(1),
        "seed_k_1": {"digits_most_first": seed, "digit_count": len(seed),
                     "decimal_value": str(value(seed, base))},
        "exact_phase_coefficients": [[str(n) for n in phase] for phase in coefficients],
        "polynomial_certificate": polynomial,
        "direct_scalar_checked_parameters": parameters,
        "ordinary_digit_transitions_checked": direct_checks,
        "additional_polynomial_phase_checks": polynomial_checks,
        "independent_digit_array_transitions_checked": 4,
    }


def main():
    source = ROOT / "results/extended_core_return_search.json"
    data = json.loads(source.read_text(encoding="utf-8"))
    requested = {950, 1010, 1106, 1502, 1538, 1634}
    records = []
    for row in data["rows"]:
        if row["base"] in requested:
            record = certify(row)
            records.append(record)
            print(json.dumps({"base": record["base"], "core_width": record["core_width"],
                              "outer_width": record["outer_prefix_width"],
                              "seed_digits": record["seed_k_1"]["digit_count"],
                              "polynomial_minimum_k": record["polynomial_certificate"]["minimum_original_parameter"]}),
                  flush=True)
    assert {row["base"] for row in records} == requested
    result = {
        "status": "six_new_to_repository_infinite_shell_families_certified",
        "proof_document": "docs/discovered-shell-families.md",
        "novelty_claimed": False,
        "sources_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                           for path in (source, Path(__file__))},
        "records": records,
        "scope": "Every integer shell parameter k >= 1 in each recorded base.",
        "limitations": ["Minimum core width concerns this exact core equation only.",
                        "No global minimum seed, literature novelty, or decimal existence is claimed."],
    }
    (ROOT / "results/discovered_shell_families.json").write_text(
        json.dumps(portable_integers(result), indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
