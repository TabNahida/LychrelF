"""Independent rational recurrence and carry-column audit of index isometry.

This checker imports neither the producer nor the reusable lifting module.
"""

from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
import json
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def add(*rows):
    return tuple(sum(x) for x in zip(*rows))


def scale(k, row):
    return tuple(k*x for x in row)


def raw_edge(old, new):
    p, t = (F(1), F(0), F(0), F(0)), (F(0), F(1), F(0), F(0))
    base, one = (F(0), F(0), F(1), F(0)), (F(0), F(0), F(0), F(1))
    cl, cr, dl, dr, el, er, hl, hr = old
    cnl, cnr, dnl, dnr, enl, enr, hnl, hnr = new
    sy = add(p, scale(hnl, base), scale(-hl, one))
    high = add(sy, scale(-hr, base), scale(hnr, one))
    low = scale(F(1, 4), add(sy, scale(-4, high), scale(-2, t),
        scale(2*(cnl+cr+dnl)+enl+er, base), scale(-2*(cl+cnr+dl)-el-enr, one)))
    zl = add(low, high, scale(cl, one), scale(-cnl, base))
    zr = add(low, high, scale(cnr, one), scale(-cr, base))
    fr = add(zl, zr, scale(dnr, one), scale(-dr, base))
    return low, fr, high


def cases():
    start = (0, 0, 0, 0, 1, 1, 0, 0)
    yield [], "odd", (-1, 4, -2, 2)
    for new in product((0, 1), repeat=8):
        low, image, high = raw_edge(start, new)
        if new[0] == new[1] and new[2] == new[3]:
            residual = add(scale(4, image), scale(-1, low),
                           (0, 0, -2*new[5]-new[7], 2*new[4]+new[6]))
            yield ["".join(map(str, new))], "odd", tuple(int(4*x) for x in residual)
        if (new[:4] == (0, 0, 0, 0) and new[4] == new[5] and new[6] == new[7]):
            yield ["".join(map(str, new))], "even", tuple(int(4*x) for x in add(low, scale(-1, high)))


def sequence(form, low, high):
    # Reconstruct hierarchy coordinates by the original fixed loop, then
    # extend the scalar recurrence independently in both directions.
    a, c, d, e = form
    p, t = (F(1, 16), F(-1, 8)), (F(5, 8), F(-1, 4))
    values = {}
    for n in range(3):
        values[n] = tuple(16*4**n*(a*p[i]+c*t[i]+(d, e)[i]) for i in (0, 1))
        p, t = tuple((-3*p[i]-2*t[i]+(2, -2)[i])/4 for i in (0, 1)), tuple((2*p[i]-4*t[i]+(4, -4)[i])/4 for i in (0, 1))
    for n in range(3, high+1):
        values[n] = tuple(-3*values[n-1][j]+12*values[n-2][j]+64*values[n-3][j] for j in (0, 1))
    for n in range(-1, low-1, -1):
        values[n] = tuple((values[n+3][j]+3*values[n+2][j]-12*values[n+1][j])/64 for j in (0, 1))
    return values


def val(value):
    x = F(value)
    assert x
    a, b, answer = x.numerator, x.denominator, 0
    while a % 3 == 0:
        a //= 3
        answer += 1
    while b % 3 == 0:
        b //= 3
        answer -= 1
    return answer


def residue(value, modulus):
    x = F(value)
    return x.numerator*pow(x.denominator, -1, modulus) % modulus


def mm(a, b, modulus=None):
    answer = [[sum(a[i][k]*b[k][j] for k in range(len(b))) for j in range(len(b[0]))] for i in range(len(a))]
    return answer if modulus is None else [[x % modulus for x in row] for row in answer]


def modular_value(form, index, modulus):
    # Binary polynomial powering modulo x^3+3*x^2-12*x-64 provides an
    # evaluator independent of the production matrix-power implementation.
    initial = sequence(form, 0, 2)
    def multiply(a, b):
        out = [0]*5
        for i in range(3):
            for j in range(3):
                out[i+j] += a[i]*b[j]
        for k in (4, 3):
            value = out[k]
            out[k-1] -= 3*value
            out[k-2] += 12*value
            out[k-3] += 64*value
        return [x % modulus for x in out[:3]]
    out, factor = [1, 0, 0], [0, 1, 0]
    while index:
        if index % 2:
            out = multiply(out, factor)
        factor = multiply(factor, factor)
        index //= 2
    return sum(out[i]*int(initial[i][0]) for i in range(3)) % modulus


def check_trace(form, trace):
    target, unit = trace["target"], F(trace["unit"])
    assert unit.numerator % 3 and unit.denominator % 3
    previous, previous_modulus = 0, 1
    for precision, row in enumerate(trace["rows"], 1):
        modulus, index = row["modulus"], row["index_residue"]
        assert row["precision"] == precision and modulus == 3**precision and 0 <= index < modulus
        assert index % previous_modulus == previous
        digit = index//previous_modulus
        assert row["base_three_digit"] == digit
        possible = [previous+t*previous_modulus for t in range(3)]
        hits = [n for n in possible if residue(unit, modulus)*modular_value(form, n, modulus) % modulus == target % modulus]
        assert hits == [index]
        previous, previous_modulus = index, modulus


def main():
    data = json.loads((ROOT/"results/dyadic_index_isometry.json").read_text())
    for name, digest in data["source_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    assert data["status"] == "all_integer_index_isometry_certified"
    assert data["canonical_congruences"] == {"a_mod3": 2, "c_mod3": 1, "d_plus_e_mod3": 0,
                                             "C_n": "d-n modulo 3", "D_n": "1-d+n modulo 3"}
    assert data["valuation_identity"] == "v_3(C_m-C_n)=v_3(m-n) for all distinct integer indices"
    assert data["digit_lift"] == {"initial_slope_mod3": -1, "higher_slope_mod3": 1,
                                  "minimum_higher_precision": 1, "requires_unit_rescaling": True}
    t = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    assert t == data["transfer"] and mm(mm(t, t), t) == data["cube"]
    b = data["lifting_matrix"]
    assert data["cube"] == [[int(i == j)+3*b[i][j] for j in range(3)] for i in range(3)]
    inverse = [list(map(F, row)) for row in data["inverse_transfer"]]
    assert mm(t, inverse) == mm(inverse, t) == [[int(i == j) for j in range(3)] for i in range(3)]
    assert [x % 3 for x in b[0]] == [0, 1, 2]
    assert data["universal_projected_derivative_mod3"] == 1
    assert data["signed_index_range"] == [-6, 9]
    source_cases = list(cases())
    assert len(source_cases) == len(data["finite_cases"]) == 69
    comparisons = 0
    for (path, parity, form), saved in zip(source_cases, data["finite_cases"]):
        assert (saved["suffix"], saved["parity"], tuple(saved["form"])) == (path, parity, form)
        a, c, d, e = form
        assert (a % 3, c % 3, (d+e) % 3) == (2, 1, 0)
        values = sequence(form, -6, 12)
        assert saved["initial_pairs"] == [list(values[n]) for n in range(3)]
        common = gcd(*(int(x) for n in range(3) for x in values[n]))
        assert common == saved["common_odd_factor"] and common % 2 and common % 3
        assert saved["signed_index_pairs"] == [{"index": n, "pair": list(map(str, values[n]))} for n in range(-6, 10)]
        for n in range(-6, 10):
            assert residue(values[n][0], 3) == (d-n) % 3
            assert residue(values[n][1], 3) == (1-d+n) % 3
            derivative = sum(b[0][j]*values[n+j][0] for j in range(3))
            assert residue(derivative, 3) == 1
            assert residue(values[n+3][0]-values[n][0], 9) == 3
        for n, m in combinations(range(-6, 10), 2):
            assert val(values[m][0]-values[n][0]) == val(m-n)
            comparisons += 1
    assert comparisons == data["pairwise_valuation_comparisons"] == 8280
    for control in data["permutation_controls"]:
        form = data["finite_cases"][control["case"]]["form"]
        modulus = 3**control["precision"]
        values = sequence(form, 0, modulus-1)
        residues = [residue(values[n][0], modulus) for n in range(modulus)]
        assert sorted(residues) == list(range(modulus))
        assert sha256(json.dumps(residues).encode()).hexdigest() == control["ordered_residues_sha256"]
    assert len(data["permutation_controls"]) == 20
    for trace in data["target_lift_traces"]:
        assert len(trace["rows"]) == 12
        check_trace(data["finite_cases"][trace["case"]]["form"], trace)
    assert len(data["target_lift_traces"]) == 48
    for anchor in data["exact_anchor_controls"]:
        form = data["finite_cases"][anchor["case"]]["form"]
        index = anchor["index"]
        assert sequence(form, min(0, index), max(2, index))[index][0] == anchor["target"]
        check_trace(form, anchor["lift"])
        assert anchor["lift"]["rows"][-1]["index_residue"] == index % (3**24)
    primitive = data["primitive_odd_normalization_control"]
    assert primitive["form"] == [-7, 28, -14, 14] and primitive["unit"] == "1/7"
    vals = sequence(primitive["form"], 0, 2)
    assert gcd(*(int(x) for n in range(3) for x in vals[n])) == primitive["common_odd_factor"] == 7
    check_trace(primitive["form"], primitive["lift"])
    names = ["results/dyadic_index_isometry.json", "scripts/validate_dyadic_index_isometry.py",
             "tests/test_dyadic_index_isometry.py"]
    result = {"status": "independent_index_isometry_checks_passed", "raw_column_cases": len(source_cases),
              "signed_valuation_comparisons": comparisons, "finite_permutations": 20,
              "target_lift_traces": 48, "exact_anchors": 5, "primitive_odd_rescaling_controls": 1,
              "r1_positive_slope_checked": True, "imports_producer_or_module": False,
              "source_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in names}}
    (ROOT/"results/dyadic_index_isometry_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print("independent index-isometry checks passed, including signed indices and unit-scaled digit lifts")


if __name__ == "__main__":
    main()
