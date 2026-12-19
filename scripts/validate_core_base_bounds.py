"""Independent rational and column-equation audit of the base-size bound.

No production bound function, generator helper, or symbolic-path arithmetic
is imported. The old column equations reconstruct the affine path directly.
"""

from collections import defaultdict
from fractions import Fraction as R
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def add(*pairs):
    return tuple(sum(p[i] for p in pairs) for i in range(2))


def scale(k, p):
    return tuple(k*v for v in p)


def constant(k):
    return (R(0), R(k))


def step(p, t, old, new):
    """Eliminate columns without using the published K,J,C,D expressions."""
    b = (R(1), R(0))
    cl, cr, dl, dr, el, er, hl, hr = old
    Cl, Cr, Dl, Dr, El, Er, Hl, Hr = new
    total_y = add(p, constant(-hl), scale(Hl, b))
    high = add(total_y, constant(Hr), scale(-hr, b))
    inner = add(scale(2, high), constant(cl+Cr+dl), scale(-Cl-cr-Dl, b), t)
    low = scale(R(1, 4), add(total_y, scale(-2, inner), constant(-el-Er), scale(El+er, b)))
    zl = add(low, high, constant(cl), scale(-Cl, b))
    zr = add(low, high, constant(Cr), scale(-cr, b))
    fr = add(zl, zr, constant(Dr), scale(-dr, b))
    return low, fr, high


def norm_squared(x, y):
    return 4*x*x - 2*x*y + 4*y*y


def strict_bound(n):
    return (13*n + (3 if n % 2 else 0))*2**n


def necessary_width(b):
    if b % 4 != 2:
        return None
    n = 1
    while b >= strict_bound(n):
        n += 1
    return n


def check_translation(data):
    assert data["bit_order"] == ["h_L", "h_R_next", "c_L", "c_R_next", "d_L", "e_L", "e_R_next", "d_R_next"]
    rows = data["assignments"]
    assert len(rows) == 256
    seen, grouped = set(), defaultdict(lambda: [R(0), R(0)])
    for row in rows:
        bits = tuple(row["bits"])
        assert bits not in seen and len(bits) == 8 and set(bits) <= {0, 1}
        seen.add(bits)
        h, j, cl, Cr, dl, el, Er, Dr = bits
        old = (cl, 0, dl, 0, el, 0, h, 0)
        new = (0, Cr, 0, Dr, 0, Er, 0, j)
        low, fr, _ = step(constant(0), constant(0), old, new)
        C, D = 4*low[1], 4*fr[1]
        assert (row["C"], row["D"]) == (C, D)
        q = norm_squared(low[1], fr[1])
        offset = low[1] + h - j
        assert R(*row["Q_translation"]) == q <= 40
        assert R(*row["even_center_offset"]) == offset and abs(offset) <= 4
        grouped[(h, j)][0] = max(grouped[(h, j)][0], q)
        grouped[(h, j)][1] = max(grouped[(h, j)][1], abs(offset))
    assert seen == set(product((0, 1), repeat=8))
    assert grouped == {(0, 0): [24, 2], (0, 1): [40, 4],
                       (1, 0): [25, R(7, 4)], (1, 1): [34, R(9, 4)]}
    assert len(data["maxima_by_h_L_h_R_next"]) == 4
    for row in data["maxima_by_h_L_h_R_next"]:
        assert [R(*row["max_Q_translation"]), R(*row["max_abs_even_center_offset"])] == grouped[(row["h_L"], row["h_R_next"])]


def check_quadratics(data):
    G = ((R(4), R(-1)), (R(-1), R(4)))
    A = ((R(-3, 4), R(-1, 2)), (R(1, 2), R(-1)))
    transformed = [[sum(A[k][i]*G[k][l]*A[l][j] for k in range(2) for l in range(2))
                    for j in range(2)] for i in range(2)]
    assert transformed == list(map(list, G))
    assert list(map(lambda x: R(*x), data["Q_A_coefficients"])) == [4, -2, 4]
    for key, ell, factor, expected in (
            ("odd_dual_remainder_coefficients", (-1, 4), R(1, 4), [R(15, 4), 0, 0]),
            ("even_dual_remainder_coefficients", (R(-7, 4), R(-1, 2)), R(1), [R(15, 16), R(-15, 4), R(15, 4)])):
        remainder = [[G[i][j] - factor*ell[i]*ell[j] for j in range(2)] for i in range(2)]
        assert [remainder[0][0], 2*remainder[0][1], remainder[1][1]] == expected
        assert list(map(lambda x: R(*x), data[key])) == expected
    assert list(map(lambda x: R(*x), data["initial_Q_values"])) == [4, 6, 1]
    assert data["identity_count"] == 3
    assert data["rational_norm_bounds"] == {"initial_strict": [5, 2], "per_step_strict": [13, 2]}
    assert max(4, 6, 1) < R(25, 4) and 40 < R(169, 4)


def coordinates(state):
    def affine(row):
        a, c, den = row
        assert den > 0 and den & (den - 1) == 0
        return R(a, den), R(c, den)
    return affine(state["low_digit"]), affine(state["high_image_digit"])


def integer_core_audit(word, b):
    n = len(word)
    assert n >= 1 and all(type(d) is int and 0 <= d < b for d in word)
    def number(digits):
        return sum(d*b**i for i, d in enumerate(reversed(digits)))
    def digits(v, width):
        assert 0 <= v < b**width
        return [(v // b**i) % b for i in reversed(range(width))]
    initial = number(word)
    value = initial
    for width in (n, n+1):
        reverse = number(digits(value, width)[::-1])
        z = value + b*reverse + b - 1 - b**width
        reverse_z = number(digits(z, width+1)[::-1])
        value = z + reverse_z + 1
        digits(value, width+1)
    assert value == (b-1)*b**(n+1) + b*initial


def check_path(row, source, index):
    base = source["base_domain"]["minimum_base"]
    assert base == source["base_domain"]["maximum_base"]
    assert row["path_index"] == index and row["base"] == base
    assert row["width"] == source["width"] and row["center_parity"] == source["center_parity"]
    all_states = source["symbolic_state_path"]
    skip = next(i for i, state in enumerate(all_states) if coordinates(state)[0][0])
    assert row["leading_Z_steps_removed"] == skip
    for state in all_states[:skip]:
        assert coordinates(state) == ((0, 0), (1, -1))
        assert state["carries"] == [0, 1, 1, 0, 0, 1, 1, 0]
    states = all_states[skip:]
    p0, t0 = coordinates(states[0])
    assert (p0, t0) in (((R(1, 2), 0), (1, -1)),
                        ((R(1, 4), R(1, 2)), (R(1, 2), -1)),
                        ((R(1, 4), R(1, 2)), (R(1, 2), 0)))
    s0 = p0[0].denominator.bit_length()-1
    assert len(row["prefixes"]) == len(states)
    for d, state in enumerate(states):
        p, t = coordinates(state)
        s = s0+2*d
        assert p[0].denominator == 2**s and p[0].numerator % 2
        assert 2**(s-1) % t[0].denominator == 0
        q = norm_squared(p[1], t[1])
        assert q < R((5+13*d)**2, 4)
        prefix = row["prefixes"][d]
        assert prefix["depth"] == d and prefix["base_coefficient_denominator_exponent"] == s
        assert R(*prefix["intercept_Q"]) == q
        if d:
            before_p, before_t = coordinates(states[d-1])
            low, fr, _ = step(before_p, before_t, states[d-1]["carries"], state["carries"])
            assert (p, t) == (low, fr)
    n = source["width"]-2*skip
    assert n == row["reduced_width"]
    if source["center_parity"] == "odd":
        assert n == 2*len(states)-1
        p, t = coordinates(states[-1])
        cl, cr, dl, dr, el, er, hl, hr = states[-1]["carries"]
        assert cl == cr and dl == dr
        middle = add(scale(2, t), constant(el), (-R(er), R(0)))
        center = add(scale(2, middle), constant(hl), (-R(hr), R(0)), scale(-1, p))
        exponent = s0+2*(len(states)-1)
        assert abs(center[1]) < 13*(len(states)-1)+8
    else:
        assert n == 2*(len(states)-1)
        p, t = coordinates(states[-2])
        low, _, high = step(p, t, states[-2]["carries"], states[-1]["carries"])
        center = add(low, scale(-1, high))
        exponent = s0+2*(len(states)-1)
        assert abs(center[1]) < R(13*(len(states)-1), 2)
    assert center == (R(*row["center_base_coefficient"]), R(*row["center_intercept"]))
    assert row["center_denominator_exponent"] == exponent
    assert center[0].denominator == 2**exponent and center[0].numerator % 2
    assert center[0]*base + center[1] == 0
    assert row["strict_base_bound"] == strict_bound(n)
    assert base < strict_bound(n) <= strict_bound(source["width"])
    integer_core_audit(source["integer_witness"]["digits_most_first"], base)


def main():
    certificate = ROOT / "results/quantitative_core_base_bounds.json"
    data = json.loads(certificate.read_text())
    for filename, digest in data["sources_sha256"].items():
        assert sha256((ROOT / filename).read_bytes()).hexdigest() == digest
    check_translation(data["translation_certificate"])
    check_quadratics(data["quadratic_identities"])
    source = json.loads((ROOT / "results/parametric_core_bases_width11.json").read_text())["accepting_paths"]
    assert len(data["saved_accepting_paths"]) == len(source) == 65
    for index, (row, original) in enumerate(zip(data["saved_accepting_paths"], source)):
        check_path(row, original, index)
    controls = json.loads((ROOT / "results/run_core_lifts.json").read_text())["source_chains"]
    assert len(data["saved_core_controls"]) == len(controls) == 71
    for index, (row, original) in enumerate(zip(data["saved_core_controls"], controls)):
        base, width = original["base"], len(original["chain"][0])
        assert row == {"source_index": index, "base": base, "width": width,
                       "size_lower_bound": necessary_width(base)}
        assert necessary_width(base) <= width and base < strict_bound(width)
        integer_core_audit(original["chain"][0], base)
    assert len(data["width_table"]) == 20
    for n, row in enumerate(data["width_table"], 1):
        assert row == {"width": n, "strict_bound": strict_bound(n),
                       "largest_admissible_base_below_bound": strict_bound(n)-2}
    assert [int(row["base"]) for row in data["large_base_examples"]] == [10**6+2, 10**12+2, 2**64+2, 2**256+2]
    for row in data["large_base_examples"]:
        assert row["necessary_width"] == necessary_width(int(row["base"]))
    sources = ("scripts/validate_core_base_bounds.py", "results/quantitative_core_base_bounds.json",
               "results/parametric_core_bases_width11.json", "results/run_core_lifts.json")
    report = {"status": "independent_quantitative_core_base_bound_audit_passed",
              "translation_assignments_checked": 256, "quadratic_identities_checked": 3,
              "symbolic_accepting_paths_checked": 65,
              "symbolic_prefixes_checked": sum(len(row["prefixes"]) for row in data["saved_accepting_paths"]),
              "saved_core_controls_checked": 71, "integer_half_steps_checked": 4*(65+71),
              "sources_sha256": {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in sources},
              "scope": "Independent finite constants, exact affine path/center reconstruction, and integer controls. The all-width theorem uses the induction and dyadic argument in the proof document."}
    (ROOT / "results/quantitative_core_base_bound_validation.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "sources_sha256"}))


if __name__ == "__main__":
    main()
