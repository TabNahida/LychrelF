"""Independent conceptual-review controls for the frozen dyadic hierarchy.

The owner module, producer, and validators are not imported. Loop digits are
derived backwards from the four paired column equations using Fractions.
"""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def plus(*values):
    return tuple(sum(value[i] for value in values) for i in (0, 1))


def times(value, scalar):
    return tuple(scalar*x for x in value)


def decode(triple):
    a, c, denominator = triple
    return F(a, denominator), F(c, denominator)


def loop_columns(p, t):
    # For carries 00001100 -> 00001100, the outermost paired column gives
    # y_L=y_R=p/2. Undo the preceding additions to recover f,z, and low.
    half = times(p, F(1, 2))
    f = plus(half, (F(1), F(-1)), times(t, -1))
    z = times(f, F(1, 2))
    low = plus(z, times(p, -1))
    return low, f, [p, low, z, z, f, f, half, half]


def ceiling(value):
    quotient, remainder = divmod(value.numerator, value.denominator)
    return quotient+bool(remainder)


def root_lifts(polynomial, initial, first_exponent, maximum):
    root, modulus = initial, 2**first_exponent
    answer = {first_exponent: root}
    while modulus < 2**maximum:
        candidates = [root, root+modulus]
        matches = [candidate for candidate in candidates if polynomial(candidate) % (2*modulus) == 0]
        assert len(matches) == 1
        root, modulus = matches[0], 2*modulus
        answer[modulus.bit_length()-1] = root
    return answer


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def eigen_and_norm():
    a = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    norm = [[F(4), F(-1)], [F(-1), F(4)]]
    inverse = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]
    assert mm(mm(transpose(a), norm), a) == norm
    assert mm(norm, inverse) == [[1, 0], [0, 1]]
    centered = [F(-17, 240), F(11, 120)]
    assert mm(mm([centered], norm), transpose([centered])) == [[F(1, 15)]]
    squares = []
    for row in ([F(1), F(0)], [F(0), F(1)], [F(1, 4), F(-1, 2)]):
        squares.append(mm(mm([row], inverse), transpose([row]))[0][0]/15)
    assert squares == [F(4, 225), F(4, 225), F(1, 225)]
    # Work with pairs (constant, coefficient of lambda), reducing lambda^2.
    multiply_lambda = lambda pair: (-16*pair[1], pair[0]-7*pair[1])
    ell = [(2, 0), (3, 1)]
    m = [[-3, -2], [2, -4]]
    left = [tuple(sum(ell[i][j]*m[i][k] for i in range(2)) for j in range(2)) for k in range(2)]
    assert left == [multiply_lambda(pair) for pair in ell]
    # Elimination by coefficient multiplication; entries are ascending powers.
    multiply = lambda x, y: [x[0]*y[0], x[0]*y[1]+x[1]*y[0], x[1]*y[1]]
    u, v = [104, 16], [34, 11]
    uu, uv, vv = multiply(u, u), multiply(u, v), multiply(v, v)
    assert [uu[i]-7*uv[i]+16*vv[i] for i in range(3)] == [120*38, 120*29, 120*8]
    for matrix in ([[ -3, -4, 2], [1, -4, 2], [0, 0, 4]],
                   [[0, 0, 1], [0, -4, 1], [16, -8, 1]]):
        square = mm(matrix, matrix)
        cube = mm(square, matrix)
        assert all(cube[i][j]+3*square[i][j]-12*matrix[i][j]-64*(i == j) == 0
                   for i in range(3) for j in range(3))
    return {"positive_definite_norm_determinant": 15, "norm_invariant": True,
            "squared_dual_radii": list(map(str, squares)),
            "eigenrow_checked_in_quadratic_quotient_ring": True,
            "elimination_coefficients_ascending": [4560, 3480, 960],
            "independently_reconstructed_cubic_operator_identities": 2}


def audit_rows(report, roots):
    rows = report["bounded_controls"]["profiles"]
    assert len(rows) == 65
    p, t = (F(1, 16), F(-1, 8)), (F(5, 8), F(-1, 4))
    threshold, q0, q1 = 2, 1, -3
    slopes, digit_checks = set(), 0
    for n, row in enumerate(rows):
        assert row["repetitions"] == n
        assert decode(row["p"]) == p and decode(row["t"]) == t
        modulus = 2**(2*n+4)
        assert p[0].denominator == modulus and p[0].numerator == q0*q0 and q0 % 2
        assert row["square_root_of_p_numerator"] == q0
        assert p[0] not in slopes
        slopes.add(p[0])
        residue = roots[2*n+4]
        minimum = residue+max(0, ceiling(F(threshold-residue, modulus)))*modulus
        assert row["unrounded_digit_lower_bound"] == threshold
        assert row["domain"] == {"residue": residue, "modulus": modulus,
                                 "minimum_base": minimum, "maximum_base": None}
        assert (p[0]*residue+p[1]).denominator == 1
        assert (t[0]*residue+t[1]).denominator == 1
        if n < len(rows)-1:
            p, t, digits = loop_columns(p, t)
            for slope, constant in digits:
                assert 0 < slope < 1
                threshold = max(threshold, ceiling(-constant/slope), ceiling((constant+1)/(1-slope)))
                digit_checks += 1
            q0, q1 = q1, q1-4*q0
    # For b=2+16k, the boundary digits reduce to these integer affine forms.
    boundary = {"source_p": (4, 1), "source_t": (8, 0), "high": (4, 0),
                "low": (1, 0), "z_left": (5, 1), "z_right": (5, 0),
                "f_left": (10, 1), "f_right": (10, 1), "y_left": (2, 0), "y_right": (2, 0)}
    assert all(0 <= slope <= 16 and 0 <= constant <= 1 for slope, constant in boundary.values())
    for k in (0, 1, 2, 17):
        b = 2+16*k
        previous_p, previous_t = F(b+2, 4), F(b-2, 2)
        high = previous_p-1
        f = (high-2+2*b)/2-previous_t
        low = (f-1)/2-high
        z_left, z_right = low+high+1, low+high
        y = f+previous_t+1-b
        values = {"source_p": previous_p, "source_t": previous_t, "high": high,
                  "low": low, "z_left": z_left, "z_right": z_right,
                  "f_left": f, "f_right": f, "y_left": y, "y_right": y}
        assert all(values[name] == slope*k+constant for name, (slope, constant) in boundary.items())
    return {"state_domains_checked": len(rows), "independent_loop_edges": len(rows)-1,
            "loop_digit_inequalities_checked": digit_checks,
            "distinct_reduced_slope_denominators": len(slopes),
            "boundary_prefix_in_k": {name: list(value) for name, value in boundary.items()}}


def numeric_controls(report):
    rows = report["bounded_controls"]["profiles"]
    cases, raw_edges, successes, failures = 0, 0, 0, 0
    for n in (0, 1, 2, 3, 8, 16, 32, 64):
        domain = rows[n]["domain"]
        for b in sorted({2, domain["minimum_base"], domain["minimum_base"]+domain["modulus"]}):
            p, t = F(b-2, 16), F(5*b-2, 8)
            legal = p.denominator == t.denominator == 1 and 0 <= p < b and 0 <= t < b
            for _ in range(n):
                y = p/2
                f = y+b-1-t
                z = f/2
                low = z-p
                digits = [p, low, z, z, f, f, y, y]
                legal = legal and all(v.denominator == 1 and 0 <= v < b for v in digits)
                raw_edges += 1
                p, t = low, f
            expected = b >= domain["minimum_base"] and b % domain["modulus"] == domain["residue"]
            assert legal == expected
            cases += 1
            successes += legal
            failures += not legal
    assert failures > 0
    return {"selected_repetitions": [0, 1, 2, 3, 8, 16, 32, 64],
            "base_prefix_cases": cases, "scalar_loop_edges": raw_edges,
            "legal_cases": successes, "illegal_cases": failures,
            "base_two_accepts_one_loop_and_rejects_two": True}


def main():
    report = json.loads((ROOT/"results/dyadic_hierarchy.json").read_text())
    validation = json.loads((ROOT/"results/dyadic_hierarchy_validation.json").read_text())
    inherited_bindings = 0
    for item in (report, validation):
        for name, digest in item["sources_and_artifacts_sha256"].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
            inherited_bindings += 1
    polynomial = lambda b: 8*b*b+29*b+38
    beta_roots = root_lifts(polynomial, 0, 1, 160)
    eigen_roots = root_lifts(lambda x: x*x+7*x+16, 1, 1, 160)
    for exponent in range(1, 11):
        assert [b for b in range(2**exponent) if polynomial(b) % 2**exponent == 0] == [beta_roots[exponent]]
    for exponent in range(1, 161):
        modulus, lam = 2**exponent, eigen_roots[exponent]
        assert (11*lam+16) % 2 == 1
        beta = -(34*lam+104)*pow(11*lam+16, -1, modulus) % modulus
        assert beta == beta_roots[exponent]
    sources = ["docs/dyadic-hierarchy.md", "lychrelf/dyadic_hierarchy.py",
               "scripts/probe_dyadic_hierarchy.py", "scripts/validate_dyadic_hierarchy.py",
               "results/dyadic_hierarchy.json", "results/dyadic_hierarchy_validation.json",
               "scripts/certify_dyadic_core_sieve.py", "scripts/parametric_core_bases.py",
               "scripts/parametric_core_recurrence.py", "docs/dyadic-core-base-sieve.md",
               "docs/dyadic-hierarchy-review.md", "scripts/review_dyadic_hierarchy.py"]
    result = {"status": "independent_dyadic_hierarchy_review_passed",
              "conceptual_defect_found": False, "frozen_bindings_verified": inherited_bindings,
              "algebra": eigen_and_norm(), "profile_audit": audit_rows(report, beta_roots),
              "hensel_controls": {"exhaustive_unique_root_exponents": list(range(1, 11)),
                                   "root_eigenrow_agreement_exponents": list(range(1, 161))},
              "numeric_controls": numeric_controls(report),
              "scope": "All-index proof and literal-key graph obstruction reviewed. Finite controls do not classify other paths, center terminations, or integer bases beyond the specified loop.",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}}
    (ROOT/"results/dyadic_hierarchy_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key not in ("source_sha256", "hensel_controls")}, indent=2))


if __name__ == "__main__":
    main()
