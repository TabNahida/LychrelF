"""Certify nonzero conic constants for every genuine dyadic center suffix.

The all-length result follows from local polynomial identities and induction.
Exhaustive short words are transcription controls, not a length extrapolation.
"""

from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_chain_acceleration import hierarchy_coefficients
from probe_width15_carry_pumping import Linear, coordinate_edge

A = ((-3, -2), (2, -4))
M = ((4, 1), (1, 4))
ELL = (2, 1)
START = (0, 0, 0, 0, 1, 1, 0, 0)
BITS = tuple(product((0, 1), repeat=8))
ORDER = ["C^2", "C*D", "D^2", "C*E", "D*E", "E^2"]


def matmul(left, right):
    return tuple(tuple(sum(a*b for a, b in zip(row, col))
                       for col in zip(*right)) for row in left)


def row_step(row):
    return tuple(sum(row[i]*A[i][j] for i in range(2)) for j in range(2))


def potential(s):
    cl, cr, dl, dr, el, er, hl, hr = s
    return cl-cr+2*(dl-dr)+el-er+2*(hl-hr)


def exact_potential(s):
    cl, cr, dl, dr, el, er, hl, hr = s
    return cl-cr+2*dl+dr+el-er-hl-2*hr


def translations(old, new):
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    return (
        -3*hnl+4*hr+2*cnl+2*cr+2*dnl+enl+er,
        2*hnl+4*dnl-4*dr+2*enl+2*er,
        3*hl-4*hnr-2*cl-2*cnr-2*dl-el-enr,
        -2*hl-4*dl+4*dnr-2*el-2*enr,
    )


def odd_center(s):
    return s[0] == s[1] and s[2] == s[3]


def even_center(old, new):
    return (new[:2] == (old[1], old[0])
            and new[2:4] == (old[3], old[2])
            and new[4] == new[5] and new[6] == new[7])


def even_numerator(old, new):
    u1, _, v1, _ = translations(old, new)
    return -7, -2, u1-4*new[6]+4*old[7], v1+4*old[6]-4*new[7]


def center_numerator(path, parity):
    terminal = path[-1] if path else START
    if parity == "odd":
        assert odd_center(terminal)
        a, c, d, e = -1, 4, -2*terminal[5]-terminal[7], 2*terminal[4]+terminal[6]
        prefix = path
    else:
        assert parity == "even" and path
        old = path[-2] if len(path) > 1 else START
        assert even_center(old, terminal)
        a, c, d, e = even_numerator(old, terminal)
        prefix = path[:-1]
    for index in range(len(prefix)-1, -1, -1):
        old = prefix[index-1] if index else START
        u1, u2, v1, v2 = translations(old, prefix[index])
        a, c, d, e = -3*a+2*c, -2*a-4*c, a*u1+c*u2+4*d, a*v1+c*v2+4*e
    return a, c, d, e


def conic_data(form):
    a, c, d, e = form
    h = 4*a*a+2*a*c+4*c*c
    j, k = 15*d+2*a+8*c, 15*e-2*a-8*c
    coefficients = [225*38, -225*29, 225*8,
                    240*(-76*j+29*k), 240*(29*j-16*k),
                    256*(38*j*j-29*j*k+8*k*k)-3000*h]
    content = gcd(*coefficients)
    return {"numerator_coefficients_a_c_d_e": list(form), "H": h, "J": j, "K": k,
            "raw_conic_coefficients": coefficients, "content": content,
            "primitive_conic_coefficients": [x//content for x in coefficients]}


def valuation3(value):
    assert value != 0
    result = 0
    while value % 3 == 0:
        value //= 3
        result += 1
    return result


def symbolic_controls():
    norm_matrix = matmul(matmul(A, M), tuple(zip(*A)))
    assert norm_matrix == tuple(tuple(16*x for x in row) for row in M)
    square = matmul(A, A)
    assert all(square[i][j]+7*A[i][j]+16*int(i == j) == 0
               for i in range(2) for j in range(2))
    assert tuple(x % 3 for x in row_step(ELL)) == ELL
    assert potential(START) == 0
    scalar_initials = {}
    for parity, row in (("odd", (-1, 4)), ("even", (-7, -2))):
        values = []
        for _ in range(2):
            values.append(2*row[0]+8*row[1])
            row = row_step(row)
        assert values == {"odd": [30, -90], "even": [-30, 210]}[parity]
        scalar_initials[parity] = values

    # Linear basis substitution proves the exact translation identity as a
    # polynomial and ties the formulas to the existing coordinate source.
    source_comparisons = 0
    for index in range(-1, 16):
        values = [int(j == index) for j in range(16)]
        old, new = tuple(values[:8]), tuple(values[8:])
        u1, u2, v1, v2 = translations(old, new)
        assert 2*(u1+v1)+u2+v2 == 4*(exact_potential(new)-exact_potential(old))
        p, t, high = coordinate_edge(Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0)), old, new)
        assert tuple(4*x for x in p) == (-3, -2, u1, v1)
        assert tuple(4*x for x in t) == (2, -4, u2, v2)
        assert tuple(high) == (1, 0, new[6]-old[7], -old[6]+new[7])
        source_comparisons += 1
    return {"dual_norm_matrix": M, "A_M_A_transpose": norm_matrix,
            "matrix_characteristic_coefficients": [1, 7, 16],
            "row_scalar_initials": scalar_initials,
            "coordinate_source_affine_basis_comparisons": source_comparisons,
            "ell_A_mod3": ELL, "initial_potential": potential(START)}


def exhaustive_local_controls():
    edges = odd = even = 0
    for old in BITS:
        assert (exact_potential(old)-potential(old)) % 3 == 0
        if odd_center(old):
            q = -2*old[5]-old[7]+2*old[4]+old[6]
            assert q+potential(old) == 3*(old[4]-old[5]+old[6]-old[7])
            odd += 1
        for new in BITS:
            u1, u2, v1, v2 = translations(old, new)
            difference = 2*(u1+v1)+u2+v2
            assert difference == 4*(exact_potential(new)-exact_potential(old))
            assert (difference-potential(new)+potential(old)) % 3 == 0
            edges += 1
            if even_center(old, new):
                _, _, d, e = even_numerator(old, new)
                assert d+e+potential(old) == 3*(-old[0]+old[1]+3*old[6]+2*old[7]-5*new[6])
                even += 1
    assert (edges, odd, even) == (65536, 64, 1024)
    return {"all_old_new_carry_pairs": edges, "odd_center_states": odd,
            "even_center_pairs": even}


def short_controls():
    counts = Counter()
    controls = {"Z_raw_valuation3": Counter(), "content_valuation3": Counter(),
                "primitive_Z_valuation3": Counter()}
    digest = sha256()
    substitutions = 0
    for length in range(3):
        for path in product(BITS, repeat=length):
            terminal = path[-1] if path else START
            parities = ["odd"] if odd_center(terminal) else []
            if path and even_center(path[-2] if length > 1 else START, terminal):
                parities.append("even")
            for parity in parities:
                form = center_numerator(path, parity)
                a, c, d, e = form
                data = conic_data(form)
                assert (d+e) % 3 == 0
                assert (2*a+8*c) % 15 == 0
                assert data["J"] % 15 == data["K"] % 15 == 0
                assert data["H"] == (60 if parity == "odd" else 15)*16**length
                assert a % 2 == 1 and c % 2 == 0
                z, content, primitive_z = data["raw_conic_coefficients"][-1], data["content"], data["primitive_conic_coefficients"][-1]
                assert (valuation3(z), valuation3(content), valuation3(primitive_z)) == (2, 2, 0)
                controls["Z_raw_valuation3"][valuation3(z)] += 1
                controls["content_valuation3"][valuation3(content)] += 1
                controls["primitive_Z_valuation3"][valuation3(primitive_z)] += 1
                for n in range(3):
                    p, q, r, s, denominator = hierarchy_coefficients(n)
                    scale = 4**n
                    assert denominator == 16*scale
                    cn, dn = a*p+2*c*r+16*d*scale, a*q+2*c*s+16*e*scale
                    assert cn % 2 == 1
                    monomials = [cn*cn, cn*dn, dn*dn, cn*scale, dn*scale, scale*scale]
                    assert sum(x*y for x, y in zip(data["raw_conic_coefficients"], monomials)) == 0
                    substitutions += 1
                counts[f"{length}_{parity}"] += 1
                record = [length, parity, ["".join(map(str, state)) for state in path], list(form), z, content]
                digest.update((json.dumps(record, separators=(",", ":"))+"\n").encode())
    assert dict(counts) == {"0_odd": 1, "1_odd": 64, "1_even": 4,
                            "2_odd": 16384, "2_even": 1024}
    assert sum(counts.values()) == 17477
    return {"maximum_suffix_edges": 2, "first_exit_restricted": False,
            "cases_by_length_and_parity": dict(counts), "total_center_cases": sum(counts.values()),
            "hierarchy_indices_for_conic_substitution": [0, 1, 2],
            "exact_conic_substitutions": substitutions,
            "valuation_histograms": {key: dict(value) for key, value in controls.items()},
            "ordered_control_records_sha256": digest.hexdigest(),
            "scope": "Finite transcription controls only; the local identities and induction prove all lengths."}


def main():
    symbolic = symbolic_controls()
    local = exhaustive_local_controls()
    short = short_controls()
    zero = conic_data(center_numerator((), "odd"))
    assert zero["raw_conic_coefficients"][-1] == -180000
    assert zero["content"] == 225 and zero["primitive_conic_coefficients"][-1] == -800
    counterexample = conic_data((11, -14, 7, -2))
    assert counterexample["raw_conic_coefficients"][-1] == 0
    assert (7-2) % 3 != 0
    counterexample["not_a_genuine_center_suffix_reason"] = "d+e=5 violates the necessary carry-potential congruence modulo three"
    names = ["docs/dyadic-suffix-nondegeneracy.md", "scripts/certify_dyadic_suffix_nondegeneracy.py",
             "docs/dyadic-short-suffixes.md", "scripts/probe_width15_carry_pumping.py",
             "scripts/certify_carry_pumping_remainder.py", "lychrelf/dyadic_chain_acceleration.py"]
    report = {
        "status": "all_length_fixed_suffix_conic_nondegeneracy_certified",
        "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
        "initial_carries": list(START), "edge_integer_matrix": A,
        "center_rows": {"odd": [-1, 4], "even_last_edge": [-7, -2]},
        "minimum_suffix_edges": {"odd": 0, "even": 1},
        "potential_coefficients": [1, -1, 2, -2, 1, -1, 2, -2],
        "exact_potential_coefficients": [1, -1, 2, 1, 1, -1, -1, -2],
        "conic_coefficient_order": ORDER,
        "universal_valuation3": {"H": 1, "Z_raw": 2, "content": 2, "primitive_Z": 0},
        "universal_congruences": ["2a+8c = 0 modulo 15", "d+e = 0 modulo 3"],
        "norm_formulas": {"odd": "60*16^k", "even": "15*16^k"},
        "symbolic_controls": symbolic, "exhaustive_local_controls": local,
        "short_word_controls": short, "zero_edge_odd_case": zero,
        "arbitrary_offsets_counterexample": counterexample,
        "scope": "Every finite center-compatible carry suffix from 00001100, odd length parameter k>=0 or even k>=1; no digit feasibility, base, hierarchy-index or suffix-length cutoff is required. This is conic nondegeneracy and a finite divisor target reduction for each fixed suffix, not an acceptance classification or a new Lychrel family.",
    }
    output = ROOT/"results/dyadic_suffix_nondegeneracy.json"
    output.write_text(json.dumps(report, indent=2)+"\n")
    print("certified all-length conic nondegeneracy: local controls 65536/64/1024; 17477 short centers; exact v3(Z_raw)=2")


if __name__ == "__main__":
    main()
