"""Independent exact algebra for the all-index base-51326 loop exclusion."""

from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Linear(tuple):
    """Coefficients of free p, t, b, and one, over exact fractions."""

    def __new__(cls, values):
        return tuple.__new__(cls, map(F, values))

    def __add__(self, other):
        if isinstance(other, int):
            other = Linear((0, 0, 0, other))
        return Linear(a+b for a, b in zip(self, other))

    __radd__ = __add__

    def __mul__(self, scalar):
        return Linear(a*scalar for a in self)

    __rmul__ = __mul__

    def __neg__(self):
        return self*-1

    def __sub__(self, other):
        return self+(-other)

    def __truediv__(self, divisor):
        return self*F(1, divisor)


def carry_edge(p, t, old, new):
    """Eliminate intermediate columns in the opposite order to the recurrence."""
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    base = Linear((0, 0, 1, 0))
    sy = p-hl+base*hnl
    high = sy+hnr-base*hr
    fl = (sy-el-enr+base*(enl+er))/2-t
    sz = fl-dl+base*dnl
    low = (sz-cl-cnr+base*(cnl+cr))/2-high
    fr = sz+dnr-base*dr
    return low, fr


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def binary_power_mod(a, exponent, modulus):
    result = eye(len(a))
    while exponent:
        if exponent & 1:
            result = [[v % modulus for v in row] for row in product(result, a)]
        a = [[v % modulus for v in row] for row in product(a, a)]
        exponent //= 2
    return result


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n)+1))


def verify_original_recurrence(report):
    words = ["10011110", "01101001", "10010011", "01100011",
             "11000010", "11000001", "11010011", "11110011"]
    path = [tuple(map(int, word)) for word in words]
    base = Linear((0, 0, 1, 0))
    p, t = (base+2)/4, base/2
    for old, new in zip(path, path[1:]):
        p, t = carry_edge(p, t, old, new)
    assert p == Linear((0, 0, F(64361, 65536), F(80466, 65536)))
    assert t == Linear((0, 0, F(16237, 32768), F(8282, 32768)))
    center0 = 4*t-p-base+1
    p1, t1 = carry_edge(p, t, path[-1], path[-1])
    center1 = 4*t1-p1-base+1
    assert center0*65536 == Linear((0, 0, -1, 51326))
    assert center1*(4*65536) == Linear((0, 0, 56727, 849838))
    free_p, free_t = Linear((1, 0, 0, 0)), Linear((0, 1, 0, 0))
    free_p, free_t = carry_edge(free_p, free_t, path[-1], path[-1])
    assert free_p == Linear((-3, -2, 7, -7))/4
    assert free_t == Linear((2, -4, 2, -2))/4
    # Homogenize with c=b-1. The center functional kills the eigenvalue 4
    # component exactly, so the second-order recurrence holds at all indices.
    operator = [[-3, -2, 7], [2, -4, 2], [0, 0, 4]]
    square = product(operator, operator)
    residual = [[square[i][j]+7*operator[i][j]+16*int(i == j) for j in range(3)] for i in range(3)]
    assert product([[-1, 4, -1]], residual) == [[0, 0, 0]]
    recurrence = report["recurrence"]
    assert recurrence["initial_C"] == [-1, 56727]
    assert recurrence["initial_D"] == [51326, 849838]
    assert recurrence["coefficients_newest_first"] == [-7, -16]
    return len(path)-1


def verify_target_reduction(report):
    t = report["recurrence"]["transfer_matrix"]
    assert t == [[0, 1], [-16, -7]]
    assert t[0][0]*t[1][1]-t[0][1]*t[1][0] == 16
    c0, c1 = report["recurrence"]["initial_C"]
    d0, d1 = report["recurrence"]["initial_D"]
    assert c0*d1-c1*d0 == -2**19*5*11*101
    assert c0 % 8 == c1 % 8 == 7
    assert product(t, [[7], [7]]) == [[7], [-161]]
    norm = [[F(16), F(7, 2)], [F(7, 2), F(1)]]
    assert product(product(list(zip(*t)), norm), t) == [[16*x for x in row] for row in norm]
    initial_norm = 16*c0*c0+7*c0*c1+c1*c1
    assert initial_norm == 2**19*6137
    assert is_prime(101) and initial_norm % 101 == 72 and pow(72, 50, 101) == 100
    divisors = [x for d in range(1, 56) if 55 % d == 0 for x in (d, -d)]
    assert sorted(x for x in divisors if x % 8 == 7) == report["frozen_necessary_target_set"] == [-1, 55]


def verify_closed_orbit(transfer, initial, saved):
    modulus, length = saved["modulus"], saved["period"]
    current = [v % modulus for v in initial]
    states = []
    for _ in range(length):
        states.append(current)
        current = [v[0] % modulus for v in product(transfer, [[x] for x in current])]
    assert states == saved["states"]
    assert current == states[0] == saved["closing_state"]
    assert len(set(map(tuple, states))) == length
    return [i for i, state in enumerate(states) if state[0] == saved["target_residue"]]


def main():
    report = json.loads((ROOT/"results/base51326_self_loop.json").read_text())
    for name, digest in report["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    prefix_edges = verify_original_recurrence(report)
    verify_target_reduction(report)
    transfer = report["recurrence"]["transfer_matrix"]
    initial = report["recurrence"]["initial_C"]
    assert verify_closed_orbit(transfer, initial, report["target_55_modular_exclusion"]) == []
    assert report["target_55_modular_exclusion"]["target_residue"] == 55 % 19 == 17
    assert verify_closed_orbit(transfer, initial, report["target_minus_one_index_restriction"]) == [0]
    assert report["target_minus_one_index_restriction"]["target_residue"] == -1 % 17 == 16
    assert report["target_minus_one_index_restriction"]["only_index_residue"] == 0

    # Sequential multiplication independently checks the producer's
    # binary-exponentiation matrix power.
    eighth = eye(2)
    for _ in range(8):
        eighth = product(transfer, eighth)
    cert = report["matrix_lifting_certificate"]
    assert cert["prime"] == 17 and cert["block_length"] == 8 and is_prime(17)
    assert eighth == cert["matrix_power"] == [[52208, 26537], [-424592, -133551]]
    b = [[(eighth[i][j]-int(i == j))//17 for j in range(2)] for i in range(2)]
    assert [[int(i == j)+17*b[i][j] for j in range(2)] for i in range(2)] == eighth
    assert b == cert["B"]
    assert cert["functional"] == [1, 0] and cert["initial_vector"] == initial
    derivative = product(product([[1, 0]], b), [[v] for v in initial])[0][0]
    assert derivative == cert["derivative_value"] == 88547776
    assert derivative % 17 == cert["derivative_residue"] == 12 != 0
    # The general induction is written in the proof document. These exact
    # coefficient decompositions audit its uniform inequalities:
    # 1+j(r+1)-(r+3)=(j-1)r+(j-2) >=0 for j>=2;
    # p(r+1)-(r+3)=(p-1)r+(p-3) >=0 for p>=3;
    # 2(r+1)-(r+2)=r >=0.
    inequality_certificates = {
        "middle_binomial_terms": {"r_coefficient": "j-1", "constant": "j-2", "domain": "j>=2,r>=0"},
        "last_binomial_term": {"r_coefficient": "p-1", "constant": "p-3", "domain": "p>=3,r>=0"},
        "unit_power_terms": {"r_coefficient": 1, "constant": 0, "domain": "r>=0"},
    }
    for control in report["finite_lifting_controls"]:
        k, modulus = control["k"], control["modulus"]
        power = binary_power_mod(eighth, k, modulus)
        residual = (product(power, [[v] for v in initial])[0][0]+1) % modulus
        assert residual == control["residual_modulus"] != 0
        valuation, unit = 0, residual
        while unit % 17 == 0:
            valuation += 1
            unit //= 17
        k_valuation, k_unit = 0, k
        while k_unit % 17 == 0:
            k_valuation += 1
            k_unit //= 17
        assert valuation == control["exact_17_adic_valuation"] == k_valuation+1
        assert unit % 17 == 12*k_unit % 17
    for row in report["exploratory_modular_probe"]["rows"]:
        modulus, period = row["modulus"], row["period"]
        assert row["status"] == "complete_closed_period"
        assert 0 < period <= report["exploratory_modular_probe"]["transition_cap_per_modulus"]
        first, second = -1 % modulus, 56727 % modulus
        start, hits = (first, second), {"-1": [], "55": []}
        for n in range(period):
            for target in hits:
                if first == int(target) % modulus:
                    hits[target].append(n)
            first, second = second, (-7*second-16*first) % modulus
            if n+1 < period:
                assert (first, second) != start
        assert (first, second) == start and hits == row["target_index_residues"]
    third = product(product(transfer, transfer), transfer)
    third_mod19 = [[x % 19 for x in row] for row in third]
    assert third_mod19 == report["rejected_mod19_matrix_period_shortcut"]["T_cubed_mod19"]
    assert third_mod19 == [[17, 14], [4, 14]] != eye(2)
    assert report["solutions"] == {"C_n_equals_minus_one": [0], "C_n_equals_55": [],
                                  "integer_center_indices": [0], "integer_base_at_zero": 51326}
    names = ["docs/base51326-self-loop.md", "scripts/certify_base51326_self_loop.py",
             "scripts/validate_base51326_self_loop.py", "results/base51326_self_loop.json"]
    result = {"status": "passed_all_index_certificate",
        "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names},
        "original_carry_prefix_edges_reconstructed": prefix_edges,
        "all_index_center_operator_identity": True,
        "necessary_target_reduction_rechecked": True,
        "complete_modular_orbits": [{"modulus": 19, "period": 3}, {"modulus": 17, "period": 8}],
        "matrix_power_and_nonzero_derivative_checked": True,
        "lifting_induction_inequality_decompositions": inequality_certificates,
        "finite_lifting_controls": len(report["finite_lifting_controls"]),
        "exploratory_closed_periods_replayed": len(report["exploratory_modular_probe"]["rows"]),
        "rejected_mod19_matrix_shortcut_checked": True,
        "all_index_conclusion": "C_n=-1 iff n=0; C_n=55 has no nonnegative-index solution; the retained center has no integer base after any positive number of inserted self-loops.",
        "proof_scope": "The mathematical matrix-lifting induction is documented; finite controls audit its implementation and are not substituted for the all-index proof."}
    (ROOT/"results/base51326_self_loop_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print("passed: original carry recurrence, target reduction, both closed modular orbits, and all-index lifting certificate")


if __name__ == "__main__":
    main()
