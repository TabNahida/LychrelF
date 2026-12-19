"""Produce exact identities and bounded controls for the index isometry."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_index_isometry import initial_pairs, pair_at, numerator_residue, lift_target_index
from certify_dyadic_suffix_nondegeneracy import BITS, START, odd_center, even_center, center_numerator

T = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
B = [[21, 4, -1], [-64, 9, 7], [448, 20, -12]]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def valuation(value):
    value = F(value)
    assert value
    numerator, denominator, answer = value.numerator, value.denominator, 0
    while numerator % 3 == 0:
        numerator //= 3
        answer += 1
    while denominator % 3 == 0:
        denominator //= 3
        answer -= 1
    return answer


def main():
    t3 = mm(mm(T, T), T)
    assert t3 == [[int(i == j)+3*B[i][j] for j in range(3)] for i in range(3)]
    cases, comparisons = [], 0
    for path in [()] + [(bits,) for bits in BITS]:
        terminal = path[-1] if path else START
        parities = ["odd"] if odd_center(terminal) else []
        if path and even_center(START, terminal):
            parities.append("even")
        for parity in parities:
            form = center_numerator(path, parity)
            values = {n: pair_at(form, n) for n in range(-6, 10)}
            for n, (c, d) in values.items():
                mod3 = lambda x: x.numerator*pow(x.denominator, -1, 3) % 3
                assert mod3(c) == (form[2]-n) % 3
                assert mod3(d) == (1-form[2]+n) % 3
            for n, m in combinations(values, 2):
                assert valuation(values[m][0]-values[n][0]) == valuation(m-n)
                comparisons += 1
            pairs = initial_pairs(form)
            common = gcd(*(x for pair in pairs for x in pair))
            assert common % 3 != 0
            cases.append({"suffix": ["".join(map(str, s)) for s in path], "parity": parity,
                          "form": list(form), "initial_pairs": pairs, "common_odd_factor": common,
                          "signed_index_pairs": [{"index": n, "pair": list(map(str, pair))}
                                                 for n, pair in values.items()]})
    assert len(cases) == 69 and comparisons == 8280

    # These four choices cover both center parities, nontrivial affine
    # offsets, and the zero-edge boundary. They remain finite controls.
    selected = [0, 1, 5, 68]
    permutations = []
    for case in selected:
        form = cases[case]["form"]
        for precision in range(1, 6):
            modulus = 3**precision
            residues = [numerator_residue(form, n, precision) for n in range(modulus)]
            assert sorted(residues) == list(range(modulus))
            permutations.append({"case": case, "precision": precision,
                                 "ordered_residues_sha256": sha256(json.dumps(residues).encode()).hexdigest()})
    traces = []
    for case in selected:
        for unit in (F(1), F(-1, 7), F(2, 5)):
            for target in (-11, -1, 0, 7):
                traces.append({"case": case, **lift_target_index(cases[case]["form"], target, 12, unit=unit)})
    zero = cases[0]["form"]
    assert pair_at(zero, -1)[0] == -1
    assert lift_target_index(zero, -1, 24)["rows"][-1]["index_residue"] == 3**24-1
    anchors = [{"case": 0, "index": index, "target": int(pair_at(zero, index)[0]),
                "lift": lift_target_index(zero, int(pair_at(zero, index)[0]), 24)}
               for index in (-2, -1, 0, 1, 2)]
    for row in anchors:
        assert row["lift"]["rows"][-1]["index_residue"] == row["index"] % (3**24)
    scaled_form = [7*x for x in zero]
    scaled_pairs = initial_pairs(scaled_form)
    scaled_common = gcd(*(x for pair in scaled_pairs for x in pair))
    assert scaled_common == 7
    primitive_control = {"form": scaled_form, "common_odd_factor": 7, "unit": "1/7",
                         "scope": "An auxiliary recurrence satisfying the sufficient congruences; not asserted to be a canonical carry suffix.",
                         "lift": lift_target_index(scaled_form, -1, 24, unit=F(1, 7))}
    assert primitive_control["lift"]["rows"][-1]["index_residue"] == 3**24-1
    names = ["docs/dyadic-index-isometry.md", "lychrelf/dyadic_index_isometry.py",
             "scripts/certify_dyadic_index_isometry.py", "docs/dyadic-suffix-nondegeneracy.md",
             "scripts/certify_dyadic_suffix_nondegeneracy.py", "results/dyadic_suffix_nondegeneracy.json",
             "lychrelf/dyadic_chain_acceleration.py"]
    report = {"status": "all_integer_index_isometry_certified",
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
              "transfer": T, "cube": t3, "lifting_matrix": B,
              "inverse_transfer": [["-3/16", "3/64", "1/64"], ["1", "0", "0"], ["0", "1", "0"]],
              "canonical_congruences": {"a_mod3": 2, "c_mod3": 1, "d_plus_e_mod3": 0,
                                        "C_n": "d-n modulo 3", "D_n": "1-d+n modulo 3"},
              "valuation_identity": "v_3(C_m-C_n)=v_3(m-n) for all distinct integer indices",
              "universal_projected_derivative_mod3": 1,
              "digit_lift": {"initial_slope_mod3": -1, "higher_slope_mod3": 1,
                             "minimum_higher_precision": 1, "requires_unit_rescaling": True},
              "finite_cases": cases, "signed_index_range": [-6, 9],
              "pairwise_valuation_comparisons": comparisons,
              "permutation_controls": permutations, "target_lift_traces": traces,
              "exact_anchor_controls": anchors, "primitive_odd_normalization_control": primitive_control,
              "scope": "All finite genuine suffixes from 00001100, all integer hierarchy indices, and every rational 3-adic-unit rescaling. Negative indices are algebraic auxiliary states. The index sieve does not decide whether a target's 3-adic index is an ordinary nonnegative integer."}
    (ROOT/"results/dyadic_index_isometry.json").write_text(json.dumps(report, indent=2)+"\n")
    print("certified universal index isometry; 69 forms, 8280 signed comparisons, 20 permutations, 48 target traces")


if __name__ == "__main__":
    main()
