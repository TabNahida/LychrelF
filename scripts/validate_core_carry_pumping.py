"""Independently check pumping domains and the self-loop polynomial proof."""

from fractions import Fraction as F
import json
from pathlib import Path

from parametric_core_bases import Domain, starts
from probe_core_carry_pumping import contains, fixed_edge, numeric_state
from validate_core_return_automaton import independent_edges


class Linear(tuple):
    """Coefficients of p, t, c=b-1, and a constant."""
    def __new__(cls, values):
        return tuple.__new__(cls, map(F, values))

    def __add__(self, other):
        if isinstance(other, int):
            other = Linear([0, 0, 0, other])
        return Linear(a + b for a, b in zip(self, other))

    __radd__ = __add__

    def __mul__(self, scalar):
        return Linear(a * scalar for a in self)

    __rmul__ = __mul__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __truediv__(self, divisor):
        return self * F(1, divisor)


def matrix_multiply(left, right):
    return [[sum(a * b for a, b in zip(row, column)) for column in zip(*right)] for row in left]


def square_coefficients(pair):
    a, c = pair
    return [a * a, 2 * a * c, c * c]


def product_coefficients(left, right):
    a, c = left
    b, d = right
    return [a * b, a * d + b * c, c * d]


def algebra_audit():
    matrix = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    q = [[F(4), F(-1)], [F(-1), F(4)]]
    assert matrix_multiply(matrix_multiply(list(zip(*matrix)), q), matrix) == q
    u0, v0 = (F(-17, 240), F(-15, 240)), (F(22, 240), F(90, 240))
    invariant = [4 * a - 2 * b + 4 * c for a, b, c in
                 zip(square_coefficients(u0), product_coefficients(u0, v0), square_coefficients(v0))]
    assert invariant == [F(8, 120), F(45, 120), F(75, 120)]

    p0, t0, base = Linear([1, 0, 0, 0]), Linear([0, 1, 0, 0]), Linear([0, 0, 1, 1])
    carry_start = tuple(map(int, "00001100"))
    cases = [(["00001100"], "even", [-7, -2, 2, 0], 4),
             (["00011100", "00111101"], "odd", [-61, 34, -34, 0], 16),
             (["00011100", "00111101", "00101110", "00011100"], "even",
              [-223, 502, -502, 0], 256)]
    suffix_forms = []
    for suffix, parity, expected, denominator in cases:
        p, t, carries = p0, t0, carry_start
        intermediate_states = []
        for raw in suffix:
            cl, cr, dl, dr, el, er, hl, hr = carries
            cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = map(int, raw)
            # Eliminate the intermediate digits via the separately derived
            # coordinate recurrence, rather than fixed_edge's z/f/y formulas.
            k = -3 * hnl + 4 * hr + 2 * cnl + 2 * cr + 2 * dnl + enl + er
            j = hnl + 2 * dnl - 2 * dr + enl + er
            c = 3 * hl - 4 * hnr - 2 * cl - 2 * cnr - 2 * dl - el - enr
            d = -2 * hl - 4 * dl + 4 * dnr - 2 * el - 2 * enr
            new_p = (-3 * p - 2 * t + base * k + c) / 4
            new_t = (2 * p - 4 * t + 2 * base * j + d) / 4
            high = p - hl + base * hnl + hnr - base * hr
            even_expression = new_p - high
            p, t, carries = new_p, new_t, tuple(map(int, raw))
            intermediate_states.append({"carry_bits": raw,
                                        "p_coefficients": list(map(str, p)),
                                        "t_coefficients": list(map(str, t)),
                                        "high_digit_coefficients": list(map(str, high))})
        cl, cr, dl, dr, el, er, hl, hr = carries
        expression = 4 * t - p + 2 * el + hl - base * (2 * er + hr)
        if parity == "even":
            expression = even_expression
        assert expression == Linear(expected) / denominator
        suffix_forms.append({"suffix": suffix, "center_parity": parity,
                             "coefficient_order": ["p", "t", "c", "constant"],
                             "center_zero_expression_coefficients": list(map(str, expression)),
                             "intermediate_states": intermediate_states})

    for a, b, required, dual, polynomial in (
            (-61, 34, 24, 1024, (119, -90, -150)),
            (-223, 502, 264, 65536, (15311, -5760, -9600))):
        assert F(4 * a * a + 2 * a * b + 4 * b * b, 15) == dual
        coefficients = [F(120 * required * required - 8 * dual, 512),
                        F(-45 * dual, 512), F(-75 * dual, 512)]
        assert coefficients == list(polynomial)
        a2, a1, a0 = polynomial
        assert a2 + a1 + a0 <= 0
        assert 4 * a2 + 2 * a1 + a0 > 0 and 4 * a2 + a1 > 0

    # Completing the square in 32K^2=8c^2+45c+75 gives the exact
    # constant 375; check its coefficients, not floating approximations.
    assert [32 * 8 - 16**2, 32 * 45 - 2 * 16 * 45, 32 * 75 - 45**2] == [0, 0, 375]
    return {"matrix_invariance": True, "initial_norm_identity": True,
            "suffix_linear_identities_checked": 3, "dual_norm_bounds_checked": 2,
            "finite_divisor_identity_checked": True, "derived_suffix_forms": suffix_forms}


def main():
    data = json.loads(Path("results/core_carry_pumping.json").read_text())
    cases = {}

    def advance(state, domain, bits):
        key = (state, domain, bits)
        edge, failure = fixed_edge(state, domain, bits)
        cases[key] = edge
        return edge

    for row in data["templates"]:
        prefix, loop, suffix = [tuple(tuple(map(int, word)) for word in row[key])
                                for key in ("prefix_carries", "repeated_carries", "suffix_carries")]
        state = next(s for s in starts() if s[2:] == prefix[0])
        domain = Domain()
        for bits in prefix[1:]:
            edge = advance(state, domain, bits)
            assert edge is not None
            state, domain = edge[:2]
        # Every nonanalytic failed prefix terminates by the fourth repetition.
        # The other statuses have a direct all-repetition proof. Five local
        # iterations here exercise their formulas without enlarging the search.
        for _ in range(5):
            suffix_state, suffix_domain = state, domain
            for bits in suffix:
                edge = advance(suffix_state, suffix_domain, bits)
                if edge is None:
                    break
                suffix_state, suffix_domain = edge[:2]
            for bits in loop:
                edge = advance(state, domain, bits)
                if edge is None:
                    break
                state, domain = edge[:2]
            if edge is None:
                break

    comparisons = 0
    for (state, domain, bits), symbolic in cases.items():
        samples = {domain.lower + i * domain.modulus for i in range(5)}
        if symbolic is not None:
            samples.add(symbolic[1].lower)
        for base in sorted(samples):
            if not contains(domain, base):
                continue
            expected = {edge for edge in independent_edges(base, numeric_state(state, base))
                        if edge[0][2:] == bits}
            observed = set()
            if symbolic is not None and contains(symbolic[1], base):
                target, target_domain, low, high, even = symbolic
                observed.add((numeric_state(target, base), low.value(base), high.value(base), contains(even, base)))
            assert observed == expected, (state, domain, bits, base)
            comparisons += 1
    report = {"status": "controlled_pumping_independent_arithmetic_checks_passed",
              "template_count": len(data["templates"]), "distinct_symbolic_fixed_edge_cases": len(cases),
              "independent_numeric_fixed_carry_edge_comparisons": comparisons,
              "self_loop_algebra": algebra_audit()}
    Path("results/core_carry_pumping_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
