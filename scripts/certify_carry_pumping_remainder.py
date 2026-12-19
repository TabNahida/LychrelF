"""Resolve the remaining twelve fixed self-loop insertion templates exactly."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import gcd, lcm
from pathlib import Path

from probe_width15_carry_pumping import Linear, coordinate_edge

ROOT = Path(__file__).resolve().parents[1]
TRANSFER = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
CONFIG = {
    "1106": {"representative": 6, "forms": {6: (16384, 5), 10: (8192, -5), 11: (8192, -5)},
             "initial_pairs": [[1, -1106], [6761, -34722], [-22767, -40306]],
             "targets": [1, 601]},
    "2": {"representative": 7, "forms": {7: (32768, 1), 8: (32768, 1), 12: (16384, -1), 13: (16384, -1)},
          "initial_pairs": [[-6335, 12670], [14249, 185646], [-182703, 179678]],
          "targets": [-6335, -7, 1, 905]},
}


def matrix_product(left, right):
    return [[sum(a*b for a, b in zip(row, column)) for column in zip(*right)] for row in left]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def source_affine(raw):
    return Linear((0, 0, F(raw[0], raw[2]), F(raw[1], raw[2])))


def suffix_form(bits, suffix, parity):
    p, t, base = Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0)), Linear((0, 0, 1, 0))
    for word in suffix:
        nxt = tuple(map(int, word))
        p, t, high = coordinate_edge(p, t, bits, nxt)
        bits = nxt
    return 4*t-p+2*bits[4]+bits[6]-base*(2*bits[5]+bits[7]) if parity == "odd" else p-high


def quadratic_coefficients(first, second):
    # Coefficients of 4*x^2+2*x*y+4*y^2 in C,D,E.
    result = []
    for i, j in ((0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2)):
        value = 4*first[i]*first[j]+first[i]*second[j]+second[i]*first[j]+4*second[i]*second[j]
        result.append(value if i == j else 2*value)
    return result


def derive_conic(norm, scale):
    fp, ft = [list(map(F, row)) for row in norm["fixed_point_coefficients_b_one"]]
    state = norm["initial_state"]
    coefficient_matrix = []
    for field, fixed in (("low_digit", fp), ("high_image_digit", ft)):
        a, c, den = state[field]
        coefficient_matrix.append([F(a, den)-fixed[0], F(c, den)-fixed[1]])
    a, b = coefficient_matrix[0]
    c, d = coefficient_matrix[1]
    det = a*d-b*c
    inverse = [[d/det, -b/det], [-c/det, a/det]]
    offsets = [-scale*F(v) for v in norm["centered_offset_coefficients_b_one"]]
    first = [inverse[0][0], inverse[1][0], offsets[0]*inverse[0][0]+offsets[1]*inverse[1][0]]
    second = [inverse[0][1], inverse[1][1], offsets[0]*inverse[0][1]+offsets[1]*inverse[1][1]]
    polynomial = quadratic_coefficients(first, second)
    polynomial[-1] -= 15*F(norm["dual_norm"])*scale**2
    denominator = lcm(*(v.denominator for v in polynomial))
    integers = [int(v*denominator) for v in polynomial]
    common = gcd(*integers)
    return {"initial_centered_coefficient_matrix": [list(map(str, row)) for row in coefficient_matrix],
            "inverse_coefficient_matrix": [list(map(str, row)) for row in inverse],
            "dual_row_scale": str(scale), "shift_coefficients_for_U_V": list(map(str, offsets)),
            "dual_norm": norm["dual_norm"], "conic_coefficient_order": ["C^2", "C*D", "D^2", "C*E", "D*E", "E^2"],
            "conic_coefficients": [v//common for v in integers]}


def modular_orbit(initial, modulus, period, targets):
    current = [x % modulus for x in initial]
    start, states = current[:], []
    for _ in range(period):
        states.append(current)
        current = [row[0] % modulus for row in matrix_product(TRANSFER, [[x] for x in current])]
    assert current == start and len(set(map(tuple, states))) == period
    return {"modulus": modulus, "period": period, "states": states, "closing_state": current,
            "target_index_residues": {str(t): [i for i, state in enumerate(states) if state[0] == t % modulus] for t in targets}}


def exploratory_periods():
    moduli = [3, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 37, 41, 43, 47, 49,
              53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]
    rows = []
    for name, config in CONFIG.items():
        for modulus in moduli:
            start = tuple(pair[0] % modulus for pair in config["initial_pairs"])
            current, hits = start, {str(t): [] for t in config["targets"]}
            for index in range(100000):
                for target in hits:
                    if current[0] == int(target) % modulus:
                        hits[target].append(index)
                a, b, c = current
                current = b, c, (64*a+12*b-3*c) % modulus
                if current == start:
                    rows.append({"group": name, "modulus": modulus, "period": index+1,
                                 "status": "complete_closed_period", "target_index_residues": hits})
                    break
            else:
                rows.append({"group": name, "modulus": modulus, "status": "cap_reached",
                             "target_index_residues_within_cap": hits})
    return {"moduli": moduli, "transition_cap_per_group_and_modulus": 100000,
            "scope": "Exploratory discovery record; only the three separately saved proof orbits are required.",
            "rows": rows}


def main():
    old = json.loads((ROOT/"results/width15_carry_pumping.json").read_text())
    remainder = [r for r in old["unresolved_templates"] if r["original_base"] in (2, 1106)]
    assert len(remainder) == 12
    assert {r["algebra_id"] for r in remainder} == {6, 7, 8, 10, 11, 12, 13}
    groups = {}
    for name, config in CONFIG.items():
        forms = []
        for algebra_id, (denominator, multiplier) in config["forms"].items():
            norm = old["norm_certificates"][algebra_id]
            bits = tuple(norm["initial_state"]["carries"])
            p, t = source_affine(norm["initial_state"]["low_digit"]), source_affine(norm["initial_state"]["high_image_digit"])
            functional = suffix_form(bits, norm["suffix"], norm["parity"])
            assert list(map(str, functional)) == norm["suffix_center_coefficients_p_t_b_one"]
            pairs = []
            for n in range(3):
                residual = p*functional[0]+t*functional[1]+Linear((0, 0, functional[2], functional[3]))
                pair = [residual[k]*denominator*4**n/multiplier for k in (2, 3)]
                assert all(v.denominator == 1 for v in pair)
                pairs.append(list(map(int, pair)))
                p, t, _ = coordinate_edge(p, t, bits, bits)
            assert pairs == config["initial_pairs"]
            forms.append({"algebra_id": algebra_id, "center_denominator": denominator,
                          "center_numerator_multiplier": multiplier,
                          "suffix_functional_p_t_b_one": list(map(str, functional)),
                          "normalized_initial_pairs": pairs})
        representative = old["norm_certificates"][config["representative"]]
        den, multiplier = config["forms"][config["representative"]]
        conic = derive_conic(representative, F(den, multiplier))
        targets = config["targets"]
        initial = [pair[0] for pair in config["initial_pairs"]]
        mod17 = modular_orbit(initial, 17, 8, targets)
        assert mod17["target_index_residues"][str(initial[0])] == [0]
        group = {"forms": forms, "normalized_initial_pairs": config["initial_pairs"],
                 "recurrence_coefficients_newest_first": [-3, 12, 64], "conic": conic,
                 "necessary_targets": targets, "mod17_orbit": mod17}
        if name == "1106":
            assert conic["conic_coefficients"] == [278, 91, 68, 228864, 645120, 630194176]
            assert 630194176 == 2**20*601
            assert mod17["target_index_residues"]["601"] == []
            group["odd_divisor_bound"] = 601
        else:
            assert conic["conic_coefficients"] == [38, -29, 8, 1046400, -537600, 8303411200]
            assert 8303411200 == 2**18*5**2*7*181
            assert mod17["target_index_residues"]["1"] == mod17["target_index_residues"]["-7"] == []
            group["mod19_orbit"] = modular_orbit(initial, 19, 9, targets)
            assert group["mod19_orbit"]["target_index_residues"]["905"] == []
            group["initial_odd_divisor_bound"] = 25*7*181
            group["odd_divisor_bound_after_5_adic_exclusion"] = 5*7*181
        groups[name] = group

    eighth = identity(3)
    for _ in range(8):
        eighth = matrix_product(eighth, TRANSFER)
    b = [[(eighth[i][j]-int(i == j))//17 for j in range(3)] for i in range(3)]
    assert [[int(i == j)+17*b[i][j] for j in range(3)] for i in range(3)] == eighth
    for name, group in groups.items():
        initial = [p[0] for p in group["normalized_initial_pairs"]]
        derivative = matrix_product(b, [[x] for x in initial])[0][0]
        assert derivative % 17 == {"1106": 11, "2": 8}[name]
        group["matrix_lifting"] = {"initial_vector": initial, "original_target": initial[0],
            "derivative_value": derivative, "derivative_residue_mod17": derivative % 17,
            "all_positive_k_identity": f"v_17(C_(8k)-({initial[0]})) = 1+v_17(k)",
            "only_integer_center_index": 0, "integer_base_at_zero": int(name)}

    names = ["docs/carry-pumping-remainder.md", "scripts/certify_carry_pumping_remainder.py",
             "scripts/probe_width15_carry_pumping.py", "results/width15_carry_pumping.json",
             "results/parametric_core_layers_width15.json", "docs/base51326-self-loop.md",
             "results/base51326_self_loop.json", "results/base51326_self_loop_validation.json"]
    result = {"status": "all_twelve_remaining_templates_resolved",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
              "resolved_saved_templates": remainder, "normalized_center_groups": groups,
              "shared_transfer_matrix": TRANSFER, "shared_matrix_eighth_power": eighth,
              "shared_B": b, "lifting_prime": 17,
              "exploratory_modular_probe": exploratory_periods(),
              "scope": "Only the twelve remaining base-two/base-1106 templates in the frozen controlled single-simple-cycle catalogue. Each has an integer center only at zero inserted loops. Other prefixes, mixed cycles, and arbitrary carry layouts remain outside this result."}
    (ROOT/"results/carry_pumping_remainder.json").write_text(json.dumps(result, indent=2)+"\n")
    print("resolved twelve templates via two exact conics, three complete modular orbits, and one shared lifting matrix")


if __name__ == "__main__":
    main()
