"""Check polynomial reversal and the two constant-drift cones independently.

This finite arithmetic audit complements the symbolic proof in
docs/polynomial-drift-review.md. It imports only the public reversal API;
the numeric oracle uses ordinary integer digit reversal.
"""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.polynomial_orbits import reverse_polynomial


def sign_below_head(values):
    return next((1 if v > 0 else -1 for v in values[1:] if v), 0)


def cone(values):
    sign = sign_below_head(values)
    return (1 if values[-1] >= 0 and sign >= 0 else
            -1 if values[-1] < 0 and sign < 0 else 0)


def evaluate(values, q):
    total = Fraction(0)
    for value in values:
        total = total*q + value
    assert total.denominator == 1
    return int(total)


def numeric_reverse(value, base):
    result = 0
    while value:
        value, digit = divmod(value, base)
        result = result*base + digit
    return result


def check(base, values, counts):
    report = reverse_polynomial(base, values)
    normalized = tuple(map(Fraction, report["normalized_coefficients"]))
    reversal = tuple(map(Fraction, report["reverse_coefficients"]))
    following = tuple(a+b for a, b in zip(normalized, reversal))
    shift = report["parameter_origin_shift"]
    assert cone(values) == cone(normalized)
    for extra in (0, 1, 2):
        q = base**(report["minimum_parameter"]+extra)
        n = evaluate(normalized, q)
        assert n > 0
        assert n == evaluate(values, q*base**shift)
        assert numeric_reverse(n, base) == evaluate(reversal, q)
        counts["direct_integer_reversal_checks"] += 1
    if cone(values):
        direction = cone(values)
        assert cone(following) == direction
        assert sign_below_head(reversal) == direction
        assert direction*(following[-1]-normalized[-1]) > 0
        counts["positive_cone_checks" if direction > 0 else "negative_cone_checks"] += 1
    counts["polynomials_checked"] += 1


def main():
    counts = {"polynomials_checked": 0, "direct_integer_reversal_checks": 0,
              "positive_cone_checks": 0, "negative_cone_checks": 0}
    for base in range(2, 13):
        for degree in range(1, 5):
            for lower in product(range(-2, 3), repeat=degree):
                for head in (1, 2, 7):
                    check(base, tuple(map(Fraction, (head, *lower))), counts)
    integral_count = counts["polynomials_checked"]
    rng = random.Random(20261019)
    for _ in range(300):
        base = rng.choice((2, 3, 4, 6, 10, 14, 20, 24, 26, 36))
        degree = rng.randrange(1, 9)
        values = [Fraction(rng.randrange(1, 40), base**rng.randrange(4))]
        values += [Fraction(rng.randrange(-100, 101), base**rng.randrange(4))
                   for _ in range(degree-1)]
        values.append(Fraction(rng.randrange(-100, 101)))
        check(base, tuple(values), counts)
    report = {"status": "independent_polynomial_reversal_and_drift_audit_passed",
              "integral_polynomials_checked": integral_count,
              "additional_supported_rational_polynomials_checked": 300,
              **counts,
              "integral_grid": {"bases": [2, 12], "degrees": [1, 4],
                                "head_choices": [1, 2, 7], "lower_coefficient_range": [-2, 2]},
              "seed": 20261019,
              "source_sha256": sha256((ROOT/"lychrelf/polynomial_orbits.py").read_bytes()).hexdigest(),
              "proof_document": "docs/polynomial-drift-review.md",
              "scope": "Finite arithmetic checks; the all-degree/all-base drift assertion is proved in the review document."}
    target = ROOT/"results/polynomial_drift_independent_validation.json"
    target.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
