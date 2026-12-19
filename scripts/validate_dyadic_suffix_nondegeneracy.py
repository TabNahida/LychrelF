"""Independently verify the carry potential and fixed-suffix conic theorem.

The local maps below are rebuilt from the original digit columns. No
producer, symbolic-coordinate, norm, or hierarchy helper is imported.
The all-length claims follow by induction from checked local identities;
the finite row controls are transcription checks, not the proof of them.
"""

from hashlib import sha256
from itertools import product
from collections import Counter
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INITIAL = tuple(map(int, "00001100"))
A = ((-3, -2), (2, -4))


def potential(s):
    cl, cr, dl, dr, el, er, hl, hr = s
    return cl-cr+2*(dl-dr)+el-er+2*(hl-hr)


def exact_potential(s):
    cl, cr, dl, dr, el, er, hl, hr = s
    return cl-cr+2*dl+dr+el-er-hl-2*hr


def raw_columns(p, t, base, unit, old, new):
    """Return four times low, high, and the next t from digit equations."""
    cl, cr, dl, dr, el, er, hl, hr = old
    nc, nr, nd, ns, ne, nf, nh, nk = new
    ysum = p-hl*unit+base*nh
    high = ysum+nk*unit-base*hr
    inner = 2*high+(cl+nr+dl)*unit-base*(nc+cr+nd)+t
    low4 = ysum-2*inner-(el+nf)*unit+base*(ne+er)
    zsum4 = 2*low4+8*high+4*(cl+nr)*unit-4*base*(nc+cr)
    t4 = zsum4+4*ns*unit-4*base*dr
    return low4, 4*high, t4


def edge(old, new):
    basis = [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    values = [raw_columns(*v, old, new) for v in basis]
    low, high, t = tuple(zip(*values))
    return tuple(low), tuple(high), tuple(t)


def odd_center(s):
    assert s[0] == s[1] and s[2] == s[3]
    return (-1, 4, -2*s[5]-s[7], 2*s[4]+s[6])


def even_allowed(old, new):
    return (new[:2] == old[1::-1] and new[2:4] == old[3:1:-1]
            and new[4] == new[5] and new[6] == new[7])


def even_center(old, new):
    assert even_allowed(old, new)
    low, high, _ = edge(old, new)
    return tuple(x-y for x, y in zip(low, high))


def pull(form, old, new):
    low, _, t = edge(old, new)
    a, c, d, e = form
    return tuple(a*low[i]+c*t[i]+4*(d if i == 2 else e if i == 3 else 0)
                 for i in range(4))


def norm(row):
    a, c = row
    return 4*a*a+2*a*c+4*c*c


def conic(form):
    a, c, d, e = form
    j, h = 15*d+2*a+8*c, 15*e-2*a-8*c
    return (225*38, -225*29, 225*8,
            240*(-76*j+29*h), 240*(29*j-16*h),
            256*(38*j*j-29*j*h+8*h*h)-3000*norm((a, c)))


def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def verify_local_identities():
    bits = list(product((0, 1), repeat=8))
    edges, odds, evens = 0, 0, 0
    for old in bits:
        assert exact_potential(old)-potential(old) == 3*(old[3]-old[6])
        if old[0] == old[1] and old[2] == old[3]:
            form = odd_center(old)
            assert sum(form[2:])+potential(old) == 3*(old[4]-old[5]+old[6]-old[7])
            odds += 1
        for new in bits:
            low, high, t = edge(old, new)
            assert low[:2] == A[0] and t[:2] == A[1]
            assert 2*(low[2]+low[3])+t[2]+t[3] == 4*(exact_potential(new)-exact_potential(old))
            assert (2*(low[2]+low[3])+t[2]+t[3]-potential(new)+potential(old)) % 3 == 0
            edges += 1
            if even_allowed(old, new):
                form = tuple(x-y for x, y in zip(low, high))
                assert form[:2] == (-7, -2)
                assert sum(form[2:])+potential(old) == 3*(-old[0]+old[1]+3*old[6]+2*old[7]-5*new[6])
                evens += 1
    assert potential(INITIAL) == 0
    assert tuple(sum((2, 1)[i]*A[i][j] for i in range(2)) % 3 for j in range(2)) == (2, 1)
    assert (edges, odds, evens) == (65536, 64, 1024)
    return {"all_carry_edges": edges, "odd_terminals": odds, "even_terminals": evens}


def multiply(row):
    return tuple(sum(row[i]*A[i][j] for i in range(2)) for j in range(2))


def verify_symbolic_inductions():
    # Polarization verifies the quadratic identity for arbitrary integer rows.
    for row in ((1, 0), (0, 1), (1, 1)):
        assert norm(multiply(row)) == 16*norm(row)
    square = [[sum(A[i][h]*A[h][j] for h in range(2)) for j in range(2)] for i in range(2)]
    assert all(square[i][j]+7*A[i][j]+16*(i == j) == 0 for i in range(2) for j in range(2))
    assert A[0][0] % 2 == 1 and A[1][0] % 2 == 0
    for start, expected in (((-1, 4), (30, -90)), ((-7, -2), (-30, 210))):
        second = multiply(start)
        assert (2*start[0]+8*start[1], 2*second[0]+8*second[1]) == expected
        assert norm(start) in (60, 240)
    # The three possible residue pairs are exhaustive given j+h=0 mod 3.
    for j in range(3):
        h = -j % 3
        assert (38*j*j-29*j*h+8*h*h) % 3 == 0
    assert valuation(3000, 3) == 1 and valuation(15, 3) == valuation(60, 3) == 1
    assert all(valuation(v, 3) == 2 for v in (225*38, 225*29, 225*8))
    assert valuation(240*15, 3) == 2
    return {"quadratic_basis_checks": 3, "mod_three_offset_pairs": 3,
            "odd_initial_norm": 60, "even_initial_norm": 240}


def finite_controls():
    # Exact raw-column pullbacks at every terminal type for lengths one/two.
    # This intentionally allows illegal first edges: it is a stronger local
    # transcription check, independent of digit bounds and hierarchy domains.
    bits = list(product((0, 1), repeat=8))
    cases = []
    for new in bits:
        if new[0] == new[1] and new[2] == new[3]:
            cases.append(pull(odd_center(new), INITIAL, new))
        if even_allowed(INITIAL, new):
            cases.append(even_center(INITIAL, new))
    counts = [len(cases)]
    for mid in bits:
        for new in bits:
            if new[0] == new[1] and new[2] == new[3]:
                cases.append(pull(pull(odd_center(new), mid, new), INITIAL, mid))
            if even_allowed(mid, new):
                cases.append(pull(even_center(mid, new), INITIAL, mid))
    counts.append(len(cases)-counts[0])
    cases.append(odd_center(INITIAL))
    for form in cases:
        a, c, d, e = form
        assert a % 2 == 1 and (2*a+8*c) % 15 == 0 and (d+e) % 3 == 0
        coefficients = conic(form)
        assert valuation(coefficients[-1], 3) == 2
        content = gcd(*coefficients)
        assert valuation(content, 3) == 2 and (coefficients[-1]//content) % 3 != 0
    abstract = (11, -14, 7, -2)
    assert conic(abstract)[-1] == 0 and sum(abstract[2:]) % 3 != 0
    assert counts == [68, 17408]
    return {"zero_edge_odd": 1, "one_edge": counts[0], "two_edges": counts[1],
            "total_actual_center_forms": len(cases), "abstract_zero_conic_counterexample": list(abstract)}


def check_saved_certificate(data):
    assert data["status"] == "all_length_fixed_suffix_conic_nondegeneracy_certified"
    assert data["initial_carries"] == list(INITIAL)
    assert data["edge_integer_matrix"] == list(map(list, A))
    assert data["center_rows"] == {"odd": [-1, 4], "even_last_edge": [-7, -2]}
    assert data["minimum_suffix_edges"] == {"odd": 0, "even": 1}
    assert data["potential_coefficients"] == [1, -1, 2, -2, 1, -1, 2, -2]
    assert data["exact_potential_coefficients"] == [1, -1, 2, 1, 1, -1, -1, -2]
    assert data["conic_coefficient_order"] == ["C^2", "C*D", "D^2", "C*E", "D*E", "E^2"]
    assert data["universal_valuation3"] == {"H": 1, "Z_raw": 2, "content": 2, "primitive_Z": 0}
    assert data["universal_congruences"] == ["2a+8c = 0 modulo 15", "d+e = 0 modulo 3"]
    assert data["norm_formulas"] == {"odd": "60*16^k", "even": "15*16^k"}
    assert data["symbolic_controls"] == {
        "dual_norm_matrix": [[4, 1], [1, 4]], "A_M_A_transpose": [[64, 16], [16, 64]],
        "matrix_characteristic_coefficients": [1, 7, 16],
        "row_scalar_initials": {"odd": [30, -90], "even": [-30, 210]},
        "coordinate_source_affine_basis_comparisons": 17, "ell_A_mod3": [2, 1], "initial_potential": 0}
    assert data["exhaustive_local_controls"] == {
        "all_old_new_carry_pairs": 65536, "odd_center_states": 64, "even_center_pairs": 1024}
    # Rebuild the ordered record digest, including path identities, from the
    # independent original-column evaluator. The producer's affine helpers
    # and hierarchy closed form are not imported.
    digest, counts = sha256(), Counter()
    bits = list(product((0, 1), repeat=8))
    substitutions = 0
    for length in range(3):
        for path in product(bits, repeat=length):
            terminal = path[-1] if path else INITIAL
            old = path[-2] if length > 1 else INITIAL
            forms = []
            if terminal[0] == terminal[1] and terminal[2] == terminal[3]:
                form = odd_center(terminal)
                for i in range(length-1, -1, -1):
                    form = pull(form, path[i-1] if i else INITIAL, path[i])
                forms.append(("odd", form))
            if path and even_allowed(old, terminal):
                form = even_center(old, terminal)
                for i in range(length-2, -1, -1):
                    form = pull(form, path[i-1] if i else INITIAL, path[i])
                forms.append(("even", form))
            for parity, form in forms:
                a, c, d, e = form
                coefficients = conic(form)
                content = gcd(*coefficients)
                assert norm((a, c)) == (60 if parity == "odd" else 15)*16**length
                assert valuation(coefficients[-1], 3) == valuation(content, 3) == 2
                p, q, r, s, scale = 1, -2, 5, -2, 1
                for _ in range(3):
                    cn, dn = a*p+2*c*r+16*d*scale, a*q+2*c*s+16*e*scale
                    assert cn % 2 == 1
                    monomials = (cn*cn, cn*dn, dn*dn, cn*scale, dn*scale, scale*scale)
                    assert sum(x*y for x, y in zip(coefficients, monomials)) == 0
                    p, q, r, s, scale = (-3*p-4*r+32*scale, -3*q-4*s-32*scale,
                                        p-4*r+32*scale, q-4*s-32*scale, 4*scale)
                    substitutions += 1
                record = [length, parity, ["".join(map(str, state)) for state in path],
                          list(form), coefficients[-1], content]
                digest.update((json.dumps(record, separators=(",", ":"))+"\n").encode())
                counts[f"{length}_{parity}"] += 1
    assert data["short_word_controls"] == {
        "maximum_suffix_edges": 2, "first_exit_restricted": False,
        "cases_by_length_and_parity": dict(counts), "total_center_cases": 17477,
        "hierarchy_indices_for_conic_substitution": [0, 1, 2], "exact_conic_substitutions": substitutions,
        "valuation_histograms": {"Z_raw_valuation3": {"2": 17477},
                                  "content_valuation3": {"2": 17477},
                                  "primitive_Z_valuation3": {"0": 17477}},
        "ordered_control_records_sha256": digest.hexdigest(),
        "scope": "Finite transcription controls only; the local identities and induction prove all lengths."}
    for key, form in (("zero_edge_odd_case", (-1, 4, -2, 2)),
                      ("arbitrary_offsets_counterexample", (11, -14, 7, -2))):
        a, c, d, e = form
        coefficients = conic(form)
        content = gcd(*coefficients)
        expected = {"numerator_coefficients_a_c_d_e": list(form), "H": norm((a, c)),
                    "J": 15*d+2*a+8*c, "K": 15*e-2*a-8*c,
                    "raw_conic_coefficients": list(coefficients), "content": content,
                    "primitive_conic_coefficients": [x//content for x in coefficients]}
        if key == "arbitrary_offsets_counterexample":
            expected["not_a_genuine_center_suffix_reason"] = "d+e=5 violates the necessary carry-potential congruence modulo three"
        assert data[key] == expected
    return {"independently_reconstructed_control_records": sum(counts.values()),
            "independently_reconstructed_conic_substitutions": substitutions,
            "ordered_control_records_digest_matches": True}


def main():
    local = verify_local_identities()
    induction = verify_symbolic_inductions()
    controls = finite_controls()
    certificate_name = "results/dyadic_suffix_nondegeneracy.json"
    data = json.loads((ROOT/certificate_name).read_text())
    for name, expected in data["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    saved = check_saved_certificate(data)
    report = {
        "status": "dyadic_suffix_nondegeneracy_independent_validation_passed",
        "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in (
            certificate_name, "scripts/validate_dyadic_suffix_nondegeneracy.py",
            "docs/dyadic-suffix-nondegeneracy.md")},
        "local_identity_checks": local, "symbolic_induction_checks": induction,
        "finite_transcription_controls": controls,
        "saved_certificate_checks": saved,
        "suffix_length_cutoff": None, "hierarchy_index_cutoff": None, "base_cutoff": None,
        "proof_scope": "Every genuine finite odd/even center suffix from carry 00001100; even suffixes need at least one edge. No digit-feasibility premise is used. Raw Z has exactly 3-adic valuation two; the primitive canonical conic has nonzero Z coprime to three. Divisor target finiteness does not itself settle recurrence target hits or the unbounded language of all suffixes.",
    }
    (ROOT/"results/dyadic_suffix_nondegeneracy_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
