"""Independent column, polynomial, and minimum-width checks in base 2906."""

from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.set_int_max_str_digits(0)

from validate_extended_core_search import rebuild

BASE = 2906


def value(word):
    result = 0
    assert word and all(type(d) is int and 0 <= d < BASE for d in word)
    for digit in word:
        result = BASE*result+digit
    return result


def column_step(word, kind):
    low, carry, result = word[::-1], int(kind == "incremented"), []
    n = len(word)
    for i in range(n+int(kind == "raw")):
        if kind == "raw":
            total = (low[i] if i < n else -1)+(low[n-i] if i else BASE-1)
        else:
            total = low[i]+low[n-1-i]
        carry, digit = divmod(total+carry, BASE)
        result.append(digit)
    if kind == "ordinary" and carry:
        result.append(carry)
    else:
        assert carry == 0
    return result[::-1]


def check_family(data):
    assert data["status"] == "base2906_ordinary_lychrel_family_certified"
    assert data["novelty_claimed"] is False
    family = data["family"]
    assert family["base"] == BASE and family["core_width"] == 15
    a = family["outer_prefix_width"]
    assert a == 1862 and family["minimum_shell_parameter_from_word_proof"] == 1
    U, V, P, Q = [family["outer_digits_most_first"][name] for name in ("U", "V", "P", "Q")]
    assert list(map(len, (U, V, P, Q))) == [a, a-1, a, a]
    d, e, c = 726, 0, 0
    backward, encoded = [], []
    for _ in range(a-2):
        backward.append(d)
        encoded.append(2*d+4*e-c)
        d, e, c = 1453*(1+c)-e-(d+1)//2, c, 1-d%2
    assert U == [1]+backward[::-1]+[1452]
    assert encoded[0] == 1452 and encoded[-1] == 5810
    assert len(set(encoded)) == 1860 and 5810 not in encoded[:-1]
    assert all(0 < s <= 5812 for s in encoded)
    assert family["outer_scalar_certificate"]["scalar_path"] == encoded
    residue, powers = 1, []
    while residue not in powers:
        powers.append(residue)
        residue = -2*residue % 5819
    assert residue == 1 and len(powers) == 2530 and powers.index(3) == 668
    assert 5818 not in powers
    u, v, p, t = map(value, (U, V, P, Q))
    ru, rv, rp, rt = map(value, (U[::-1], V[::-1], P[::-1], Q[::-1]))
    C, D = BASE**(a-1), BASE**a
    assert p == u+1+BASE*rv
    assert t == v+ru
    assert p+rt+1 == BASE*(u+1)
    assert rp+ru == D
    assert [int(family["outer_values"][key]) for key in ("u", "v", "p", "t")] == [u, v, p, t]
    assert (U[0], V[-1], P[0], Q[-1]) == (1, BASE-3, BASE-1, BASE-2)
    core = [family["central_digits_most_first"][name] for name in ("W", "Z", "F_W", "Y", "final_core")]
    assert list(map(len, core)) == [15, 16, 16, 17, 17]
    assert core[-1] == [BASE-1]+core[0]+[0]
    for i in range(4):
        assert column_step(core[i], "raw" if i%2 == 0 else "incremented") == core[i+1]
    coefficients, reversals = [], []
    for i in (0, 2):
        m, x, z = len(core[i]), value(core[i]), value(core[i+1])
        rx, rz = value(core[i][::-1]), value(core[i+1][::-1])
        coefficients.extend([[(u+1)*BASE**m*C, (x-BASE**m)*C, v],
                             [p*BASE**m*C, (z+1)*C, t-D]])
        reversals.extend([[rv*BASE**(m+1)*C, (rx+1)*BASE*C, ru-D],
                          [(rt+1)*BASE**m*C, (rz-BASE**(m+1))*C, rp]])
    assert coefficients == [[int(c) for c in row] for row in family["exact_phase_coefficients"]]
    for i in range(4):
        target = coefficients[i+1] if i < 3 else [coefficients[0][0]*BASE**2, coefficients[0][1]*BASE, coefficients[0][2]]
        assert [x+y for x, y in zip(coefficients[i], reversals[i])] == target
        phase = family["polynomial_certificate"]["phases"][i]
        assert list(map(Fraction, phase["coefficients"])) == coefficients[i]
        assert list(map(Fraction, phase["reverse_coefficients"])) == reversals[i]
    parameters = [1, 2, 7, 25]
    transitions = 0
    for k in parameters:
        words = [U+[BASE-1]*k+core[0]+[0]*k+V,
                 P+[0]*(k-1)+core[1]+[BASE-1]*(k-1)+Q,
                 U+[BASE-1]*k+core[2]+[0]*k+V,
                 P+[0]*(k-1)+core[3]+[BASE-1]*(k-1)+Q]
        final = U+[BASE-1]*(k+1)+core[0]+[0]*(k+1)+V
        for before, after in zip(words, words[1:]+[final]):
            assert before[0] != before[-1] and before[0] != 0
            assert column_step(before, "ordinary") == after
            transitions += 1
        if k == 1:
            assert words+[final] == family["phase_words_at_k_1"]
            assert len(words[0]) == family["seed_k_1"]["digit_count"] == 3740
            assert words[0] == family["seed_k_1"]["digits_most_first"]
            assert value(words[0]) == int(family["seed_k_1"]["decimal_value"])
    return {"outer_identities": 4, "core_half_steps": 4,
            "outer_scalar_states": 1860, "outer_modular_order": 2530,
            "exact_value_and_reversal_coefficient_triples": 8,
            "coefficient_return_identities": 4, "ordinary_column_transitions": transitions,
            "sample_parameters": parameters, "seed_digits": 3740}


def main():
    data = json.loads((ROOT/"results/base2906_shell_family.json").read_text())
    for name, expected in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected
    checks = check_family(data)
    search = json.loads((ROOT/"results/base2906_core_search.json").read_text())
    graph = rebuild(search["rows"][0])
    assert graph["minimum_core_width"] == 15
    assert data["family"]["core_accepting_witness"] == search["rows"][0]["core"]
    sources = ["scripts/validate_base2906_family.py", "scripts/validate_extended_core_search.py",
               "scripts/validate_core_return_automaton.py", "scripts/core_return_automaton.py",
               "results/base2906_shell_family.json", "results/base2906_core_search.json",
               "docs/base2906-smt-family.md"]
    result = {"status": "independent_base2906_family_validation_passed", "checks": checks,
              "independent_minimum_width_graph": graph,
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "The four exact outer equations, four core half-steps, and polynomial coefficient identities prove the stated all-k family with the documented digit domains. Finite full-word checks audit implementation."}
    (ROOT/"results/base2906_shell_family_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "checks": checks, "graph": graph}))


if __name__ == "__main__":
    main()
