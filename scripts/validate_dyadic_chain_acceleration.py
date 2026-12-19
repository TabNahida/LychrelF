"""Independent column, polynomial, and scalar audit of the acceleration theorem."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
import json
from itertools import product as bit_products
from pathlib import Path

from validate_base2906_carry_structure import edge, restrict, integer_return

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/dyadic_chain_acceleration.json"


def product(a, b):
    out = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, column)) for column in zip(*b)] for row in a]


def algebra():
    a = [[F(-3, 4), F(-1, 2)], [F(1, 2), F(-1)]]
    q = [[4, -1], [-1, 4]]
    inv = [[F(4, 15), F(1, 15)], [F(1, 15), F(4, 15)]]
    assert mm(mm(list(zip(*a)), q), a) == q
    assert mm(q, inv) == [[1, 0], [0, 1]]
    z = ([F(2, 240), F(-17, 240)], [F(68, 240), F(22, 240)])
    f = [F(38), F(29), F(8)]
    zz = [sum(q[i][j]*product(z[i], z[j])[k] for i in range(2) for j in range(2))
          for k in range(3)]
    assert zz == [x/120 for x in f]
    for functional, scale in (([1, 0], 450), ([0, 1], 450), ([F(1, 4), F(-1, 2)], 1800)):
        dual = mm(mm([functional], inv), [[x] for x in functional])[0][0]
        assert dual/120 == F(1, scale)
    margins = []
    comparisons = (
        ([F(13, 15), F(2, 15)], 450, [F(2, 3), F(1, 6), 0]),
        ([F(-13, 15), F(13, 15)], 450, [F(2, 3), F(-47, 30), F(11, 15)]),
        ([F(-8, 15), F(8, 15)], 450, [F(1, 5), F(-19, 30), F(4, 15)]),
        ([F(8, 15), F(7, 15)], 450, [F(1, 5), F(13, 30), F(1, 5)]),
        ([F(-4, 15), F(4, 15)], 1800, [F(1, 20), F(-19, 120), F(1, 15)]),
        ([F(-11, 15), F(11, 15)], 1800, [F(31, 60), F(-131, 120), F(8, 15)]),
    )
    for linear, denominator, expected in comparisons:
        margin = [x-y/denominator for x, y in zip(product(linear, linear), f)]
        assert margin == expected
        # Substitute b=s+2; nonnegative coefficients prove the required signs.
        shifted = [margin[0]+2*margin[1]+4*margin[2], margin[1]+4*margin[2], margin[2]]
        assert all(value >= 0 for value in shifted)
        assert linear[0]+2*linear[1] > 0
        margins.append([str(value) for value in shifted])
    extra_margins = []
    for linear, expected, start in (
        ([F(11, 30), F(2, 15)], [F(1, 20), F(1, 30), 0], 2),
        ([F(1, 30), F(7, 15)], [F(-1, 12), F(-1, 30), F(1, 5)], 2),
        ([F(-29, 30), F(7, 15)], [F(17, 20), F(-29, 30), F(1, 5)], 4),
    ):
        margin = [x-y/450 for x, y in zip(product(linear, linear), f)]
        assert margin == expected
        shifted = [margin[0]+start*margin[1]+start*start*margin[2],
                   margin[1]+2*start*margin[2], margin[2]]
        assert shifted[0] > 0 and all(x >= 0 for x in shifted)
        assert linear[0]+start*linear[1] > 0
        extra_margins.append([str(x) for x in shifted])
    assert product([-2, 1], [19, 24]) == [-38, -29, 24]
    return {"norm_invariance": True, "full_initial_norm": True, "dual_norms": 3,
            "exact_squared_margins": 6, "nonnegative_shifted_margins": margins,
            "exit_bound_margins": extra_margins,
            "size_bound_factorization": True}


def domains(rows):
    bits = tuple(map(int, "00001100"))
    initial = tuple(map(int, "10001110"))
    digits = edge((F(1, 4), F(1, 2)), (F(1, 2), F(-1)), initial, bits)
    domain = restrict((2, 4, 2, None), list(digits.values()))
    p, t = digits["low_core_digit"], digits["f_high"]
    coefficients = (1, -2, 5, -2, 16)
    residue, modulus = 0, 1
    for n, row in enumerate(rows):
        assert row["repetitions"] == n and row["coefficients"] == list(coefficients)
        pp, qq, rr, ss, dd = coefficients
        assert p == (F(pp, dd), F(qq, dd)) and t == (F(rr, dd//2), F(ss, dd//2))
        while modulus < dd:
            options = [x for x in (residue, residue+modulus)
                       if (8*x*x+29*x+38) % (2*modulus) == 0]
            assert len(options) == 1
            residue, modulus = options[0], 2*modulus
        assert domain == (residue, modulus, residue, None)
        assert (row["residue"], row["modulus"], row["minimum_base"]) == (residue, modulus, residue)
        if n+1 < len(rows):
            digits = edge(p, t, bits, bits)
            domain = restrict(domain, list(digits.values()))
            assert domain is not None
            p, t = digits["low_core_digit"], digits["f_high"]
            coefficients = (-3*pp-4*rr+2*dd, -3*qq-4*ss-2*dd,
                            pp-4*rr+2*dd, qq-4*ss-2*dd, 4*dd)
    return {"exact_domains": len(rows), "self_loop_edges": len(rows)-1,
            "boundary_edges": 1, "last_root_exponent": modulus.bit_length()-1}


def numeric_walk(base, wanted=None):
    assert base % 16 == 2
    p, t = F(base-2, 16), F(5*base-2, 8)
    wanted_state = None
    for n in range(base.bit_length()+2):
        if n == wanted:
            wanted_state = [int(p), int(t)]
        next_p = (-3*p-2*t+2*(base-1))/4
        next_t = (p-2*t+2*(base-1))/2
        digits = [p, next_p, p+next_p, next_t, p/2]
        if not all(x.denominator == 1 and 0 <= x < base for x in digits):
            assert next_p.denominator != 1
            numerator = int(-3*p-2*t+2*(base-1))
            row = {"base": base, "maximum_loop_repetitions": n,
                   "last_state": [int(p), int(t)],
                   "first_failed_low_numerator_mod_four": numerator % 4}
            return row, wanted_state, n+1
        p, t = next_p, next_t
    raise AssertionError("direct arithmetic exceeded the proved size bound")


def main():
    data = json.loads((ROOT/INPUT).read_text())
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    identities = algebra()
    center = data["all_index_direct_centers"]
    pairs = [[a, 375//a] for a in range(1, 20) if 375 % a == 0 and a < 375//a]
    assert pairs == center["complete_positive_factor_pairs"]
    candidates = []
    for u, v in pairs:
        x, y = (v-u)//2, (v+u)//2
        if x >= 61 and (x-29) % 16 == 0 and y % 32 == 0:
            candidates.append(((x-29)//16, y//32))
    assert candidates == [(2, 2)]
    # Restriction of Q to each center line and exact completed square.
    assert 4*4**2-2*4+4 == 60
    assert 4-2*F(-7, 2)+4*F(-7, 2)**2 == 60
    assert [x-32*y for x, y in zip(product([29, 16], [29, 16]), [38, 29, 8])] == [-375, 0, 0]
    assert all((8+k) % 15 for k in (-2, 2))
    assert [k for k in (-2, 2) if (2+k) % 15 == 0] == [-2]
    assert center["odd_centers"] == []
    assert center["even_centers"] == [{"base": 2, "repetitions": 0, "core_digits": [0, 0, 0, 1]}]
    integer_return(2, [0, 0, 0, 1])
    domain_checks = domains(data["domain_controls"])
    histogram, digest, additions = Counter(), sha256(), 0
    for base in range(2, 65537, 16):
        row, _, steps = numeric_walk(base)
        additions += steps
        histogram[row["maximum_loop_repetitions"]] += 1
        value, valuation = 8*base*base+29*base+38, 0
        while value % 2 == 0:
            value //= 2
            valuation += 1
        assert row["maximum_loop_repetitions"] == (valuation-4)//2
        digest.update((json.dumps(row, sort_keys=True, separators=(",", ":"))+"\n").encode())
    saved = data["numeric_controls"]
    assert saved["bases"] == sum(histogram.values()) == 4096
    assert saved["maximum_repetition_histogram"] == {str(k): v for k, v in sorted(histogram.items())}
    assert saved["terminal_rows_digest"] == digest.hexdigest()
    for row in data["large_jump_controls"]:
        terminal, selected, steps = numeric_walk(row["base"], row["repetitions"])
        assert terminal == row["terminal"] and selected == row["state"]
        assert terminal["maximum_loop_repetitions"] == row["maximum_repetitions"]
        additions += steps
    for row in data["examples"]:
        assert numeric_walk(row["base"])[0] == row
    exit_assignments, legal_edges = 0, 0
    old_bits = tuple(map(int, "00001100"))
    for row in data["all_exit_controls"]:
        base = row["base"]
        _, state, _ = numeric_walk(base, row["repetitions"])
        assert state is not None
        actual = []
        for new_bits in bit_products((0, 1), repeat=8):
            values = edge((F(0), F(state[0])), (F(0), F(state[1])), old_bits, new_bits)
            numbers = {key: a*base+c for key, (a, c) in values.items()}
            exit_assignments += 1
            if all(x.denominator == 1 and 0 <= x < base for x in numbers.values()):
                actual.append({"carries": list(new_bits),
                               "state": [int(numbers["low_core_digit"]), int(numbers["f_high"])]})
        assert actual == row["edges"]
        legal_edges += len(actual)
        assert len(actual) in ((1, 2) if base == 2 else (2, 4))
    sources = (INPUT, "scripts/validate_dyadic_chain_acceleration.py",
               "scripts/validate_base2906_carry_structure.py", "docs/dyadic-chain-acceleration.md")
    report = {"status": "independent_dyadic_chain_acceleration_validation_passed",
              "algebra": identities, "domains": domain_checks,
              "numeric_bases": 4096, "large_jump_controls": len(data["large_jump_controls"]),
              "direct_loop_attempts": additions,
              "all_exit_states": len(data["all_exit_controls"]),
              "all_exit_carry_assignments": exit_assignments, "all_exit_legal_edges": legal_edges,
              "all_index_center_factor_pairs": len(pairs), "only_center_base": 2,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "Independent exact polynomial margins, original column-domain replay, separate root lifting, and direct loop arithmetic. No new producer or acceleration-module function is imported; all-index claims use the documented invariant and integrality theorem."}
    (ROOT/"results/dyadic_chain_acceleration_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ("sources_sha256", "scope", "algebra")}))


if __name__ == "__main__":
    main()
