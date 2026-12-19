"""Independent carry, conic, and lifting audit for the twelve-template remainder.

Imports only the separate Fraction arithmetic helper from the frozen
base-51326 validator, never the current or earlier pumping producers.
"""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, isqrt, lcm
from pathlib import Path

from validate_base51326_self_loop import Linear, carry_edge, product, eye

ROOT = Path(__file__).resolve().parents[1]
BASE = Linear((0, 0, 1, 0))


def initial_state(bits):
    return {"01100110": (Linear((0, 0, 0, 0)), BASE-1),
            "11100110": (BASE/2, BASE-1),
            "10001110": ((BASE+2)/4, (BASE-2)/2),
            "10011110": ((BASE+2)/4, BASE/2)}["".join(map(str, bits))]


def suffix(p, t, bits, words, parity):
    for word in words:
        nxt = tuple(map(int, word))
        high = p-bits[6]+BASE*nxt[6]+nxt[7]-BASE*bits[7]
        p, t = carry_edge(p, t, bits, nxt)
        bits = nxt
    return 4*t-p+2*bits[4]+bits[6]-BASE*(2*bits[5]+bits[7]) if parity == "odd" else p-high


def affine_record(value):
    assert value[0] == value[1] == 0
    den = lcm(value[2].denominator, value[3].denominator)
    return [int(value[2]*den), int(value[3]*den), den]


def verify_form(item, old, source):
    algebra_id = item["algebra_id"]
    norm = old["norm_certificates"][algebra_id]
    template = next(x for x in old["unresolved_templates"] if x["algebra_id"] == algebra_id)
    row = source["accepting_paths"][template["source_row"]]
    path = [tuple(s["carries"]) for s in row["symbolic_state_path"]]
    depth = template["insertion_depth"]
    p, t = initial_state(path[0])
    for a, b in zip(path[:depth], path[1:depth+1]):
        p, t = carry_edge(p, t, a, b)
    assert affine_record(p) == norm["initial_state"]["low_digit"]
    assert affine_record(t) == norm["initial_state"]["high_image_digit"]
    bits = path[depth]
    assert list(bits) == norm["initial_state"]["carries"]
    assert norm["suffix"] == ["".join(map(str, w)) for w in path[depth+1:]]
    assert norm["parity"] == row["center_parity"]
    free_p, free_t = Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0))
    functional = suffix(free_p, free_t, bits, norm["suffix"], norm["parity"])
    assert list(map(str, functional)) == item["suffix_functional_p_t_b_one"]
    initial_p, initial_t = p, t
    derived = []
    for n in range(3):
        residual = suffix(p, t, bits, norm["suffix"], norm["parity"])
        scale = F(item["center_denominator"]*4**n, item["center_numerator_multiplier"])
        values = [residual[i]*scale for i in (2, 3)]
        assert all(v.denominator == 1 for v in values)
        derived.append(list(map(int, values)))
        p, t = carry_edge(p, t, bits, bits)
    assert derived == item["normalized_initial_pairs"]
    loop_p, loop_t = carry_edge(free_p, free_t, bits, bits)
    assert loop_p[:2] == (F(-3, 4), F(-1, 2))
    assert loop_t[:2] == (F(1, 2), F(-1))
    assert loop_p[3] == -loop_p[2] and loop_t[3] == -loop_t[2]
    operator = [[-3, -2, 4*loop_p[2]], [2, -4, 4*loop_t[2]], [0, 0, 4]]
    square, cube = product(operator, operator), product(product(operator, operator), operator)
    assert all(cube[i][j]+3*square[i][j]-12*operator[i][j]-64*int(i == j) == 0
               for i in range(3) for j in range(3))
    assert 4**3+3*4**2-12*4-64 == 0
    dp, dt = Linear((0, 0, loop_p[2], loop_p[3])), Linear((0, 0, loop_t[2], loop_t[3]))
    fp, ft = (8*dp-2*dt)/15, (2*dp+7*dt)/15
    return initial_p, initial_t, functional, fp, ft


def verify_conic(group, inputs):
    p, t, functional, fp, ft = inputs
    conic = group["conic"]
    t0 = [[x-y for x, y in zip(p[2:], fp[2:])], [x-y for x, y in zip(t[2:], ft[2:])]]
    assert [list(map(str, row)) for row in t0] == conic["initial_centered_coefficient_matrix"]
    inv = [list(map(F, row)) for row in conic["inverse_coefficient_matrix"]]
    assert product(t0, inv) == eye(2) and product(inv, t0) == eye(2)
    offset = fp*functional[0]+ft*functional[1]+Linear((0, 0, functional[2], functional[3]))
    scale = F(conic["dual_row_scale"])
    shifts = [-scale*x for x in offset[2:]]
    assert list(map(str, shifts)) == conic["shift_coefficients_for_U_V"]
    qinv = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]
    a = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    assert product(product(a, qinv), list(zip(*a))) == qinv
    line = [functional[0], functional[1]]
    dual = product(product([line], qinv), [[x] for x in line])[0][0]
    assert dual == F(conic["dual_norm"]) == 1
    # Form the quadratic matrix in (C,D,E) directly; the producer instead
    # expands separate coordinate squares and cross-products.
    change = [[1, 0], [0, 1], shifts]
    row_map = product(change, inv)
    q3 = product(product(row_map, qinv), list(zip(*row_map)))
    q3[2][2] -= scale**2
    coefficients = [q3[0][0], 2*q3[0][1], q3[1][1], 2*q3[0][2], 2*q3[1][2], q3[2][2]]
    den = lcm(*(x.denominator for x in coefficients))
    integers = [int(x*den) for x in coefficients]
    common = gcd(*integers)
    assert [x//common for x in integers] == conic["conic_coefficients"]


def verify_orbit(initial, saved):
    modulus, period = saved["modulus"], saved["period"]
    a, b, c = [v % modulus for v in initial]
    states, start = [], [a, b, c]
    for _ in range(period):
        states.append([a, b, c])
        a, b, c = b, c, (64*a+12*b-3*c) % modulus
    assert states == saved["states"] and [a, b, c] == start == saved["closing_state"]
    assert len(set(map(tuple, states))) == period
    for target, hits in saved["target_index_residues"].items():
        assert hits == [i for i, row in enumerate(states) if row[0] == int(target) % modulus]


def main():
    report = json.loads((ROOT/"results/carry_pumping_remainder.json").read_text())
    for name, digest in report["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    old = json.loads((ROOT/"results/width15_carry_pumping.json").read_text())
    source = json.loads((ROOT/"results/parametric_core_layers_width15.json").read_text())
    remaining = [x for x in old["unresolved_templates"] if x["original_base"] in (2, 1106)]
    assert report["resolved_saved_templates"] == remaining and len(remaining) == 12
    ids = {x["algebra_id"] for x in remaining}
    assert ids == {6, 7, 8, 10, 11, 12, 13}
    groups = report["normalized_center_groups"]
    checked_ids = set()
    for name, group in groups.items():
        inputs = []
        for item in group["forms"]:
            inputs.append(verify_form(item, old, source))
            checked_ids.add(item["algebra_id"])
            assert item["normalized_initial_pairs"] == group["normalized_initial_pairs"]
        verify_conic(group, inputs[0])
        initial = [x[0] for x in group["normalized_initial_pairs"]]
        assert all(c % 8 == 1 for c in initial)
        assert (-3+12+64) % 8 == 1
        verify_orbit(initial, group["mod17_orbit"])
        if name == "1106":
            assert group["conic"]["conic_coefficients"] == [278, 91, 68, 228864, 645120, 630194176]
            assert 630194176 == 2**20*601 and all(601 % d for d in range(2, isqrt(601)+1))
            signed = [-601, -1, 1, 601]
            assert sorted(c for c in signed if c % 8 == 1) == group["necessary_targets"] == [1, 601]
            assert group["mod17_orbit"]["target_index_residues"]["601"] == []
        else:
            assert name == "2"
            assert group["conic"]["conic_coefficients"] == [38, -29, 8, 1046400, -537600, 8303411200]
            assert 8303411200 == 2**18*25*7*181
            assert 1046400 % 25 == 537600 % 25 == 0 and 8303411200 % 125 != 0
            assert group["odd_divisor_bound_after_5_adic_exclusion"] == 6335 == 5*7*181
            signed = [c for d in range(1, 6336) if 6335 % d == 0 for c in (d, -d)]
            assert sorted(c for c in signed if c % 8 == 1) == group["necessary_targets"] == [-6335, -7, 1, 905]
            assert group["mod17_orbit"]["target_index_residues"]["1"] == []
            assert group["mod17_orbit"]["target_index_residues"]["-7"] == []
            verify_orbit(initial, group["mod19_orbit"])
            assert group["mod19_orbit"]["target_index_residues"]["905"] == []
        assert group["mod17_orbit"]["target_index_residues"][str(initial[0])] == [0]
    assert checked_ids == ids

    transfer = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    assert report["shared_transfer_matrix"] == transfer
    square = product(transfer, transfer)
    fourth = product(square, square)
    eighth = product(fourth, fourth)
    assert eighth == report["shared_matrix_eighth_power"]
    b = report["shared_B"]
    assert [[int(i == j)+17*b[i][j] for j in range(3)] for i in range(3)] == eighth
    assert report["lifting_prime"] == 17
    for name, group in groups.items():
        initial = [x[0] for x in group["normalized_initial_pairs"]]
        cert = group["matrix_lifting"]
        derivative = product(b, [[v] for v in initial])[0][0]
        assert initial == cert["initial_vector"]
        assert derivative == cert["derivative_value"]
        assert derivative % 17 == cert["derivative_residue_mod17"] == {"1106": 11, "2": 8}[name]
        assert cert["original_target"] == initial[0]
        assert cert["only_integer_center_index"] == 0 and cert["integer_base_at_zero"] == int(name)
        c0, d0 = group["normalized_initial_pairs"][0]
        assert c0*int(name)+d0 == 0
    exploratory_rows = report["exploratory_modular_probe"]["rows"]
    for row in exploratory_rows:
        assert row["status"] == "complete_closed_period"
        modulus, period = row["modulus"], row["period"]
        assert 0 < period <= report["exploratory_modular_probe"]["transition_cap_per_group_and_modulus"]
        group = groups[row["group"]]
        start = [pair[0] % modulus for pair in group["normalized_initial_pairs"]]
        current, hits = start[:], {str(t): [] for t in group["necessary_targets"]}
        for n in range(period):
            for target in hits:
                if current[0] == int(target) % modulus:
                    hits[target].append(n)
            current = [v[0] % modulus for v in product(transfer, [[x] for x in current])]
            if n+1 < period:
                assert current != start
        assert current == start and hits == row["target_index_residues"]
    # The all-k implication is the already proved general matrix lifting
    # lemma; the complete hypotheses have been checked for both vectors.
    names = ["docs/carry-pumping-remainder.md", "scripts/certify_carry_pumping_remainder.py",
             "scripts/validate_carry_pumping_remainder.py", "results/carry_pumping_remainder.json",
             "scripts/validate_base51326_self_loop.py", "docs/base51326-self-loop.md"]
    result = {"status": "passed_all_index_resolution",
              "source_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in names},
              "resolved_saved_templates": 12, "independently_reconstructed_forms": len(checked_ids),
              "normalized_center_equations": 2, "all_index_operator_identities": 7,
              "independent_conic_expansions": 2, "complete_modular_orbits": 3,
              "shared_matrix_power_checked": True, "nonzero_lifting_derivatives": {"1106": 11, "2": 8},
              "exploratory_closed_periods_replayed": len(exploratory_rows),
              "conclusion": "Both normalized equations have an integer center base only at index zero; all twelve controlled templates exclude every positive insertion count.",
              "scope": "The frozen controlled single-simple-cycle catalogue only; no arbitrary mixed, nested, or edited carry paths are excluded."}
    (ROOT/"results/carry_pumping_remainder_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print("passed: seven original forms, two all-index conics, three closed modular periods, and both lifting hypotheses")


if __name__ == "__main__":
    main()
