"""Separate conceptual-review controls for the all-width base bound.

This reconstructs polynomial identities from the paired columns, checks
the finite constants, and audits API boundaries without changing any
previous certificate or validator output.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_base_bounds import strict_core_base_bound, maximum_possible_core_base, minimum_width_from_base_size
from validate_core_return_automaton import independent_edges, initial_states, odd_center


def variable(name):
    return {(name,): F(1)}


def add(*terms):
    result = {}
    for factor, polynomial in terms:
        for monomial, coefficient in polynomial.items():
            result[monomial] = result.get(monomial, F(0)) + factor*coefficient
    return {m: c for m, c in result.items() if c}


def multiply(p, q):
    result = {}
    for a, x in p.items():
        for b, y in q.items():
            monomial = tuple(sorted(a+b))
            result[monomial] = result.get(monomial, F(0))+x*y
    return {m: c for m, c in result.items() if c}


def evaluate(polynomial, values):
    result = F(0)
    for monomial, coefficient in polynomial.items():
        for name in monomial:
            coefficient *= values.get(name, 0)
        result += coefficient
    return result


def q(x, y):
    return 4*x*x-2*x*y+4*y*y


def polynomial_review():
    names = "p t b cl cr dl dr el er hl hr Cl Cr Dl Dr El Er Hl Hr".split()
    p, t, b, cl, cr, dl, dr, el, er, hl, hr, Cl, Cr, Dl, Dr, El, Er, Hl, Hr = map(variable, names)
    # Recover p',t' directly from the two low/high addition pairs.
    ysum = add((1, p), (-1, hl), (1, multiply(b, Hl)))
    high = add((1, ysum), (1, Hr), (-1, multiply(b, hr)))
    fl = add((F(1, 2), ysum), (F(-1, 2), el), (F(-1, 2), Er),
             (F(1, 2), multiply(b, add((1, El), (1, er)))), (-1, t))
    low = add((F(1, 2), fl), (-1, high), (F(-1, 2), cl), (F(-1, 2), Cr),
              (F(-1, 2), dl), (F(1, 2), multiply(b, add((1, Cl), (1, cr), (1, Dl)))))
    fr = add((2, low), (2, high), (1, cl), (1, Cr), (1, Dr),
             (-1, multiply(b, add((1, Cl), (1, cr), (1, dr)))))
    K = add((-3, Hl), (4, hr), (2, Cl), (2, cr), (2, Dl), (1, El), (1, er))
    J = add((1, Hl), (2, Dl), (-2, dr), (1, El), (1, er))
    C = add((3, hl), (-4, Hr), (-2, cl), (-2, Cr), (-2, dl), (-1, el), (-1, Er))
    D = add((-2, hl), (-4, dl), (4, Dr), (-2, el), (-2, Er))
    assert low == add((F(-3, 4), p), (F(-1, 2), t), (F(1, 4), multiply(b, K)), (F(1, 4), C))
    assert fr == add((F(1, 2), p), (-1, t), (F(1, 2), multiply(b, J)), (F(1, 4), D))
    rows, largest_q, largest_even = [], F(0), F(0)
    bits = ["hl", "Hr", "cl", "Cr", "dl", "el", "Er", "Dr"]
    for pattern in product((0, 1), repeat=8):
        values = dict(zip(bits, pattern))
        x, y = evaluate(low, values), evaluate(fr, values)
        offset = x+values["hl"]-values["Hr"]
        largest_q, largest_even = max(largest_q, q(x, y)), max(largest_even, abs(offset))
        rows.append((pattern, x, y, q(x, y), offset))
    assert (largest_q, largest_even) == (40, 4)
    certificate = json.loads((ROOT/"results/quantitative_core_base_bounds.json").read_text())
    recorded = {tuple(row["bits"]): row for row in certificate["translation_certificate"]["assignments"]}
    assert len(recorded) == len(rows) == 256
    for pattern, x, y, norm, offset in rows:
        row = recorded[pattern]
        assert (row["C"], row["D"], F(*row["Q_translation"]), F(*row["even_center_offset"])) == (4*x, 4*y, norm, offset)
    x, y = variable("x"), variable("y")
    Q = add((4, multiply(x, x)), (-2, multiply(x, y)), (4, multiply(y, y)))
    ax, ay = add((F(-3, 4), x), (F(-1, 2), y)), add((F(1, 2), x), (-1, y))
    assert add((4, multiply(ax, ax)), (-2, multiply(ax, ay)), (4, multiply(ay, ay))) == Q
    odd = add((-1, x), (4, y))
    assert add((1, Q), (F(-1, 4), multiply(odd, odd))) == add((F(15, 4), multiply(x, x)))
    even = add((F(-7, 4), x), (F(-1, 2), y))
    residual = add((1, x), (-2, y))
    assert add((1, Q), (-1, multiply(even, even))) == add((F(15, 16), multiply(residual, residual)))
    return {"full_affine_polynomial_identities": 2, "quadratic_polynomial_identities": 3,
            "translation_assignments": 256, "maximum_translation_Q": 40, "maximum_even_offset": 4}


def boundary_review():
    zero_bases = 0
    for base in range(2, 259, 4):
        state = (0, base-1, 0, 1, 1, 0, 0, 1, 1, 0)
        edges = list(independent_edges(base, state))
        assert {target for target, *_ in edges} == set(initial_states(base))
        assert len(edges) == 4 and all(high == base-1 and not even for _, low, high, even in edges)
        assert not odd_center(base, state)
        zero_bases += 1
    previous = 0
    for n in range(1, 1025):
        bound = (13*n+(3 if n % 2 else 0))*2**n
        assert bound > previous and bound % 4 == 0
        assert strict_core_base_bound(n) == bound and maximum_possible_core_base(n) == bound-2
        assert minimum_width_from_base_size(bound-2) == n
        assert minimum_width_from_base_size(bound+2) == n+1
        previous = bound
    for b in (3, 4, 5, 8, 10**6, 2**256):
        assert minimum_width_from_base_size(b) is None
    return {"zero_class_sample_bases": zero_bases, "api_widths_checked": 1024,
            "inverse_boundary_checks": 2048, "incompatible_residue_controls": 6}


def main():
    sources = ("docs/quantitative-core-base-bounds.md", "lychrelf/core_base_bounds.py",
               "scripts/certify_core_base_bounds.py", "scripts/validate_core_base_bounds.py",
               "results/quantitative_core_base_bounds.json", "docs/parametric-core-base-classification.md",
               "scripts/validate_core_return_automaton.py", "scripts/review_core_base_bounds.py",
               "docs/core-base-bound-review.md")
    before = {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}
    controls = {**polynomial_review(), **boundary_review()}
    assert before == {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}
    result = {"status": "independent_conceptual_review_no_correctness_defect_found",
              "proof_document": "docs/core-base-bound-review.md", "sources_sha256": before,
              "controls": controls, "findings": [],
              "reviewed_arguments": ["Dyadic rationality plus exact negative 2-adic valuation gives an ordinary absolute-value lower bound.",
                                     "The Q norm bounds all intercepts by a strict linear majorant.",
                                     "Odd and even center estimates use the correct source depths and denominator exponents.",
                                     "Initial zero-class removal preserves the base and removes two digits per step.",
                                     "The API implements necessary size/residue conditions only, with exact integer thresholds."],
              "limits": ["This is an independent mathematical/code review with exact algebra controls, not proof-assistant certification.",
                         "The inherited complete folded recurrence and the base-congruence theorem remain proof dependencies.",
                         "Sampled zero-class transitions and API boundaries support, but do not replace, the all-width reasoning in the review."]}
    (ROOT/"results/core_base_bound_review.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(controls))


if __name__ == "__main__":
    main()
