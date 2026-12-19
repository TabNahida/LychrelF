"""Certify the all-index exclusion of positive 51326 terminal self-loops.

The proof uses a closed mod-19 orbit, a mod-17 matrix period, and a
nonzero first derivative for the elementary matrix lifting lemma.
No bounded recurrence scan is used to infer the all-index conclusion.
"""

from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TRANSFER = ((0, 1), (-16, -7))
INITIAL_C = (-1, 56727)
INITIAL_D = (51326, 849838)


def multiply(left, right):
    return tuple(tuple(sum(left[i][k]*right[k][j] for k in range(len(right)))
                       for j in range(len(right[0]))) for i in range(len(left)))


def power(matrix, exponent):
    result = tuple(tuple(int(i == j) for j in range(len(matrix))) for i in range(len(matrix)))
    while exponent:
        if exponent & 1:
            result = multiply(result, matrix)
        matrix = multiply(matrix, matrix)
        exponent >>= 1
    return result


def apply(matrix, vector):
    return tuple(sum(a*b for a, b in zip(row, vector)) for row in matrix)


def orbit(modulus, length):
    current = tuple(v % modulus for v in INITIAL_C)
    initial, states = current, []
    for _ in range(length):
        states.append(list(current))
        current = tuple(v % modulus for v in apply(TRANSFER, current))
    assert current == initial
    assert len(set(map(tuple, states))) == length
    return {"modulus": modulus, "period": length, "states": states,
            "closing_state": list(current)}


def valuation(value, prime):
    assert value != 0
    count = 0
    while value % prime == 0:
        value //= prime
        count += 1
    return count


def exploratory_periods():
    moduli = [3, 5, 7, 11, 13, 17, 19, 23, 25, 31, 37, 41, 49, 55, 61, 71, 73, 79, 89, 97, 101, 109]
    rows = []
    for modulus in moduli:
        initial = tuple(v % modulus for v in INITIAL_C)
        current, hits = initial, {"-1": [], "55": []}
        for index in range(100000):
            for target in hits:
                if current[0] == int(target) % modulus:
                    hits[target].append(index)
            current = tuple(v % modulus for v in apply(TRANSFER, current))
            if current == initial:
                rows.append({"modulus": modulus, "status": "complete_closed_period",
                             "period": index+1, "target_index_residues": hits})
                break
        else:
            rows.append({"modulus": modulus, "status": "cap_reached", "transitions": 100000,
                         "target_index_residues_within_cap": hits})
    return {"moduli": moduli, "transition_cap_per_modulus": 100000,
            "used_in_proof": [19, 17], "rows": rows}


def main():
    prior = json.loads((ROOT/"results/width15_carry_pumping.json").read_text())
    recurrence = prior["new_base_recurrences"]["51326"]
    assert recurrence["initial_pairs"] == [list(x) for x in zip(INITIAL_C, INITIAL_D)]
    assert recurrence["recurrence_coefficients_newest_first"] == [-7, -16]
    assert recurrence["all_index_necessary_center_numerators"] == [-1, 55]
    mod19, mod17 = orbit(19, 3), orbit(17, 8)
    assert 55 % 19 not in [s[0] for s in mod19["states"]]
    assert [i for i, s in enumerate(mod17["states"]) if s[0] == -1 % 17] == [0]
    matrix_eighth = power(TRANSFER, 8)
    identity = ((1, 0), (0, 1))
    assert all((matrix_eighth[i][j]-identity[i][j]) % 17 == 0 for i in range(2) for j in range(2))
    derivative = tuple(tuple((matrix_eighth[i][j]-identity[i][j])//17 for j in range(2)) for i in range(2))
    derivative_value = apply(derivative, INITIAL_C)[0]
    assert derivative_value == 88547776 and derivative_value % 17 == 12

    # These finite congruence controls are explicitly separated from the
    # induction that proves the lifting lemma for all positive k.
    # Matrix arithmetic modulo one more power checks exact valuations
    # without constructing enormous recurrence terms.
    controls = []
    for r in range(4):
        modulus = 17**(r+2)
        for unit in (1, 2, 16, 18):
            k = unit*17**r
            result, base = ((1, 0), (0, 1)), tuple(tuple(x % modulus for x in row) for row in matrix_eighth)
            exponent = k
            while exponent:
                if exponent & 1:
                    result = tuple(tuple(x % modulus for x in row) for row in multiply(result, base))
                base = tuple(tuple(x % modulus for x in row) for row in multiply(base, base))
                exponent >>= 1
            residual = (apply(result, INITIAL_C)[0]+1) % modulus
            assert residual != 0 and valuation(residual, 17) == r+1
            assert residual//17**(r+1) % 17 == unit*12 % 17
            controls.append({"k": k, "modulus": modulus, "residual_modulus": residual,
                             "exact_17_adic_valuation": r+1})

    names = ["docs/base51326-self-loop.md", "scripts/certify_base51326_self_loop.py",
             "docs/width15-carry-pumping.md", "results/width15_carry_pumping.json",
             "results/width15_carry_pumping_validation.json", "results/width15_carry_pumping_review.json"]
    report = {
        "status": "all_nonnegative_indices_resolved",
        "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
        "recurrence": {"coefficients_newest_first": [-7, -16], "initial_C": list(INITIAL_C),
                       "initial_D": list(INITIAL_D), "transfer_matrix": [list(r) for r in TRANSFER]},
        "frozen_necessary_target_set": [-1, 55],
        "target_55_modular_exclusion": {**mod19, "target_residue": 55 % 19},
        "target_minus_one_index_restriction": {**mod17, "target_residue": -1 % 17,
                                               "only_index_residue": 0},
        "matrix_lifting_certificate": {"prime": 17, "block_length": 8,
            "matrix_power": [list(r) for r in matrix_eighth], "B": [list(r) for r in derivative],
            "functional": [1, 0], "initial_vector": list(INITIAL_C),
            "derivative_value": derivative_value, "derivative_residue": derivative_value % 17,
            "all_positive_k_identity": "v_17(C_(8k)+1) = 1 + v_17(k)",
            "proof": "Binomial induction: S^(p^r)=I+p^(r+1)B_r with B_r=B mod p; then k=p^r*u and p does not divide u."},
        "finite_lifting_controls": controls,
        "exploratory_modular_probe": exploratory_periods(),
        "rejected_mod19_matrix_period_shortcut": {
            "T_cubed_mod19": [[x % 19 for x in row] for row in power(TRANSFER, 3)],
            "reason": "The initial vector has period three but T cubed is not the identity matrix modulo 19."},
        "solutions": {"C_n_equals_minus_one": [0], "C_n_equals_55": [],
                      "integer_center_indices": [0], "integer_base_at_zero": 51326},
        "scope": "The fixed shortest base-51326 carry prefix followed by n copies of its terminal 11110011 self-loop and the retained immediate odd center. Every positive n has no integer center base. Other loops, edited paths, wider prefixes, and other unresolved templates are not classified.",
    }
    (ROOT/"results/base51326_self_loop.json").write_text(json.dumps(report, indent=2)+"\n")
    print("all-index target equations resolved; mod-19 period 3; mod-17 period 8; derivative residue 12")


if __name__ == "__main__":
    main()
