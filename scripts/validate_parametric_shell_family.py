"""Independently check the new literal family and the other outer obstruction."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.set_int_max_str_digits(0)

# This frozen independent literal concatenator does not use the family's
# constructor or coefficient formulas. All its arithmetic takes a base.
from review_base2906_independent import add, block_polynomial, number, reverse


def powers_minus_two(modulus):
    powers, seen, value = [], set(), 1
    while value not in seen:
        seen.add(value)
        powers.append(value)
        value = -2*value % modulus
    assert value == 1
    return powers


def ordinary_columns(word, base):
    answer, carry = [], 0
    for low, high in zip(word[::-1], word):
        carry, digit = divmod(low+high+carry, base)
        answer.append(digit)
    if carry:
        answer.append(carry)
    return answer[::-1]


def verify_family(data):
    assert data["status"] == "base27026_ordinary_lychrel_family_certified"
    f, b, a = data["family"], 27026, 4497
    assert f["base"] == b and f["outer_prefix_width"] == a and f["core_width"] == 13
    assert f["minimum_shell_parameter_from_word_proof"] == 1
    U, V, P, Q = [f["outer_digits_most_first"][name] for name in ("U", "V", "P", "Q")]
    assert list(map(len, (U, V, P, Q))) == [a, a-1, a, a]
    d, e, c = 6756, 0, 0
    backward, scalars = [], []
    for _ in range(a-2):
        backward.append(d)
        scalars.append(2*d+4*e-c)
        d, e, c = 13513*(1+c)-e-(d+1)//2, c, 1-d%2
    assert U == [1]+backward[::-1]+[13512]
    assert len(set(scalars)) == 4495 and scalars[0] == 13512 and scalars[-1] == 54050
    assert scalars == f["outer_scalar_certificate"]["scalar_path"]
    powers = powers_minus_two(54059)
    assert len(powers) == 27029 and powers.index(3) == 22532 and 54058 not in powers
    assert a == len(powers)-powers.index(3)
    rejected = powers_minus_two(102659)
    assert len(rejected) == 5100 and 3 not in rejected
    assert data["other_new_core_base_outer_obstruction"]["base"] == 51326
    assert data["other_new_core_base_outer_obstruction"]["outer_shell_exists"] is False
    u, v, p, t = [number(word, b) for word in (U, V, P, Q)]
    assert p == u+1+b*reverse(v, b, a-1)
    assert t == v+reverse(u, b, a)
    assert p+reverse(t, b, a)+1 == b*(u+1)
    assert reverse(p, b, a)+reverse(u, b, a) == b**a
    assert (U[0], V[-1], P[0], Q[-1]) == (1, b-3, b-1, b-2)
    core = [f["central_digits_most_first"][name] for name in ("W", "Z", "F_W", "Y", "final_core")]
    assert list(map(len, core)) == [13, 14, 14, 15, 15]
    assert core[-1] == [b-1]+core[0]+[0]
    for i in range(4):
        x, r = number(core[i], b), number(core[i][::-1], b)
        output = x+b*r+b-1-b**len(core[i]) if i%2 == 0 else x+r+1
        assert output == number(core[i+1], b)
        assert 0 <= output < b**len(core[i+1])
    fixed = lambda word: ("fixed", word, 0)
    run = lambda digit, offset=0: ("run", digit, offset)
    blocks = [[fixed(U), run(b-1), fixed(core[0]), run(0), fixed(V)],
              [fixed(P), run(0, -1), fixed(core[1]), run(b-1, -1), fixed(Q)],
              [fixed(U), run(b-1), fixed(core[2]), run(0), fixed(V)],
              [fixed(P), run(0, -1), fixed(core[3]), run(b-1, -1), fixed(Q)]]
    values = [block_polynomial(word, b) for word in blocks]
    reversals = [block_polynomial(word, b, True) for word in blocks]
    for i in range(4):
        assert [values[i].get(j, 0) for j in (2, 1, 0)] == list(map(int, f["exact_phase_coefficients"][i]))
        phase = f["polynomial_certificate"]["phases"][i]
        assert [reversals[i].get(j, 0) for j in (2, 1, 0)] == list(map(Fraction, phase["reverse_coefficients"]))
        expected = values[i+1] if i < 3 else {j: coefficient*b**j for j, coefficient in values[0].items()}
        assert add(values[i], reversals[i]) == expected
    checked = 0
    for k in (1, 2, 7, 25):
        words = [U+[b-1]*k+core[0]+[0]*k+V,
                 P+[0]*(k-1)+core[1]+[b-1]*(k-1)+Q,
                 U+[b-1]*k+core[2]+[0]*k+V,
                 P+[0]*(k-1)+core[3]+[b-1]*(k-1)+Q,
                 U+[b-1]*(k+1)+core[0]+[0]*(k+1)+V]
        for before, after in zip(words, words[1:]):
            assert before[0] and before[0] != before[-1]
            assert ordinary_columns(before, b) == after
            checked += 1
        if k == 1:
            assert words == f["phase_words_at_k_1"]
            assert words[0] == f["seed_k_1"]["digits_most_first"]
            assert len(words[0]) == f["seed_k_1"]["digit_count"] == 9008
            decimal = str(number(words[0], b))
            assert decimal == f["seed_k_1"]["decimal_value"] and len(decimal) == 39918
    return {"base": b, "outer_scalar_states": len(scalars), "outer_order": len(powers),
            "outer_integer_identities": 4, "core_half_steps": 4,
            "literal_value_and_reversal_polynomials": 8, "coefficient_identities": 4,
            "ordinary_column_transitions": checked, "seed_digits": 9008,
            "seed_decimal_encoding_digits": 39918, "other_base_rejected_outer_order": len(rejected)}


def main():
    source = "results/parametric_discovered_shell_family.json"
    data = json.loads((ROOT/source).read_text())
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
    checks = verify_family(data)
    sources = [source, "scripts/validate_parametric_shell_family.py",
               "scripts/review_base2906_independent.py", "docs/parametric-core-layers.md"]
    result = {"status": "independent_literal_family_and_outer_obstruction_verified", "checks": checks,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "Exact literal polynomial identities on k>=1 plus canonical unequal endpoints prove the whole family. Finite full-word controls audit implementation."}
    (ROOT/"results/parametric_discovered_shell_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "checks": checks}))


if __name__ == "__main__":
    main()
