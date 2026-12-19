"""Independently check one-run normalization, reversals, and extreme drift.

Use coefficient grids with known normalization exponents, direct integer
digit arithmetic, and first-repeat residue orbits. The review and scope are
recorded in docs/one-run-boundary-audit.md.
"""

from fractions import Fraction
from itertools import groupby
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.one_run_boundaries import (
    canonical_one_run, one_run_bulk_constraints, reverse_one_run_coefficients,
)


def digits(number, base):
    result = []
    while number:
        number, digit = divmod(number, base)
        result.append(digit)
    return result[::-1]


def value(word, base):
    result = 0
    for digit in word:
        result = result * base + digit
    return result


def main():
    bases = (2, 3, 4, 5, 6, 8, 9, 10, 12, 17, 18, 33, 36)
    coefficient_cases = integer_checks = 0
    for base in bases:
        n = base - 1
        for normalized in sorted({1, 2, n, base + 1, 2 * n, 3 * base - 1}):
            if normalized % base == 0:
                continue
            alpha = Fraction(normalized % n, n)
            for origin in (-3, -1, 0, 1, 3):
                scale = Fraction(1, base ** origin) if origin >= 0 else base ** (-origin)
                leading = Fraction(normalized, n) * scale
                for offset in (-base * base, -3, 0, 2, base * base):
                    constant = offset - alpha
                    record = canonical_one_run(base, leading, constant)
                    assert record["boundary_origin_exponent"] == origin
                    proof = reverse_one_run_coefficients(base, leading, constant)
                    reverse_leading, reverse_constant = map(Fraction, proof["reverse_coefficients"])
                    head, tail = record["prefix_width"], record["suffix_width"]
                    minimum = record["minimum_parameter"]
                    # The last parameter makes the bulk longer than either boundary.
                    for parameter in (minimum, minimum + 1, minimum + head + tail + 12):
                        number = leading * base ** parameter + constant
                        assert number.denominator == 1
                        word = digits(int(number), base)
                        length = parameter - origin - tail
                        canonical = (record["prefix_digits_most_first"]
                                     + [record["bulk_digit"]] * length
                                     + record["suffix_digits_most_first"])
                        assert word == canonical
                        assert value(word[::-1], base) == reverse_leading * base ** parameter + reverse_constant
                        if parameter == minimum + head + tail + 12:
                            runs = [(digit, len(list(group))) for digit, group in groupby(word)]
                            assert max(runs, key=lambda item: item[1]) == (record["bulk_digit"], length)
                        integer_checks += 1
                    coefficient_cases += 1

    # Direct first-repeat detection independently checks every transient and period.
    residue_checks = 0
    for base in range(2, 151):
        n = base - 1
        for digit in range(1, n):
            record = one_run_bulk_constraints(base, digit)
            residue = digit
            seen, trajectory = {}, []
            while residue not in seen:
                seen[residue] = len(trajectory)
                trajectory.append(residue)
                residue = 2 * residue % n
            transient = seen[residue]
            period = len(trajectory) - transient
            assert transient == record["transient_doublings"]
            assert record["can_be_on_boundary_cycle"] == (transient == 0)
            if residue == 0:
                assert record["eventual_bulk"] == "extreme"
            else:
                assert record["eventual_minimum_bulk_period"] == period
            residue_checks += 1

    # Follow all initial digits beyond their transient in the excluded base family.
    trajectories = edges = extreme_edges = 0
    excluded_bases = (2, 3, 5, 9, 17, 33, 65)
    for base in excluded_bases:
        n = base - 1
        for digit in range(base):
            for sign in (-1, 1):
                leading = Fraction(1) + Fraction(digit, n)
                constant = Fraction(sign * base * base) - Fraction(digit, n)
                seen_boundaries = set()
                for step in range(n.bit_length() + 8):
                    record = canonical_one_run(base, leading, constant)
                    bulk = record["bulk_digit"]
                    key = tuple(record[field] for field in
                                ("prefix_value", "bulk_digit", "suffix_value", "suffix_width"))
                    assert key not in seen_boundaries
                    seen_boundaries.add(key)
                    if step >= n.bit_length() - 1:
                        assert bulk in (0, n)
                    proof = reverse_one_run_coefficients(base, leading, constant)
                    ar, cr = map(Fraction, proof["reverse_coefficients"])
                    successor = canonical_one_run(base, leading + ar, constant + cr)
                    if bulk == 0:
                        assert cr.denominator == 1 and cr >= 1 and constant >= 0
                        assert successor["bulk_digit"] == 0
                        assert successor["suffix_width"] >= record["suffix_width"]
                        extreme_edges += 1
                    if bulk == n:
                        assert cr.denominator == 1 and cr <= -1 and constant < 0
                        assert successor["bulk_digit"] == n
                        assert successor["suffix_width"] >= record["suffix_width"]
                        extreme_edges += 1
                    assert successor["bulk_digit"] % n == 2 * bulk % n
                    leading, constant = leading + ar, constant + cr
                    edges += 1
                trajectories += 1

    report = {
        "status": "independent_one_run_boundary_audit_passed",
        "proof_review": "docs/one-run-boundary-audit.md",
        "coefficient_bases": list(bases),
        "coefficient_cases": coefficient_cases,
        "integer_digit_and_reversal_checks": integer_checks,
        "independent_complete_residue_orbits": residue_checks,
        "residue_maximum_base": 150,
        "power_of_two_minus_one_bases": list(excluded_bases),
        "power_of_two_trajectories": trajectories,
        "power_of_two_edges": edges,
        "absorbing_extreme_edges": extreme_edges,
        "issues": [],
        "formal_proof_kernel": False,
        "scope": "One growing constant-digit run with canonical finite boundaries; no general Lychrel nonexistence claim.",
    }
    output = Path(__file__).resolve().parents[1] / "results/one_run_boundary_independent_validation.json"
    output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
