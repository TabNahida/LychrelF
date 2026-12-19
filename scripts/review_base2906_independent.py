#!/usr/bin/env python3
"""Independent review checks for the base-2906 proof and bounded SMT model.

Word polynomials are built by literal block concatenation, without using
the certificate generator's coefficient formulas or polynomial engine.
The minimum-width BFS starts from the separate 256-carry initial oracle.
"""

from collections import deque
from fractions import Fraction
from hashlib import sha256
import copy
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/"scripts"))
sys.set_int_max_str_digits(0)

from validate_core_return_automaton import initial_states, independent_edges
from lychrelf.bounded_core_smt import core_problem, solve
from validate_bounded_core_smt import validate_model


def number(word, base):
    result = 0
    for digit in word:
        assert type(digit) is int and 0 <= digit < base
        result = result*base+digit
    return result


def fixed_digits(value, base, width):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result[::-1]


def reverse(value, base, width):
    return number(fixed_digits(value, base, width)[::-1], base)


def add(a, b):
    result = dict(a)
    for degree, value in b.items():
        result[degree] = result.get(degree, 0)+value
    return {degree: value for degree, value in result.items() if value}


def multiply(a, b):
    result = {}
    for i, x in a.items():
        for j, y in b.items():
            result[i+j] = result.get(i+j, 0)+x*y
    return {degree: value for degree, value in result.items() if value}


def block_polynomial(blocks, base, reversed_word=False):
    result = {}
    for kind, item, offset in (blocks[::-1] if reversed_word else blocks):
        if kind == "fixed":
            digits = item[::-1] if reversed_word else item
            scale, value = {0: base**len(digits)}, {0: number(digits, base)}
        else:
            factor = Fraction(1, base) if offset == -1 else Fraction(1)
            scale = {1: factor}
            value = {1: Fraction(item, base-1)*factor, 0: -Fraction(item, base-1)}
        result = add(multiply(result, scale), value)
    return result


def check_literal_family(data):
    family = data["family"]
    b, a = 2906, 1862
    outer = family["outer_digits_most_first"]
    U, V, P, Q = (outer[name] for name in ("U", "V", "P", "Q"))
    assert list(map(len, (U, V, P, Q))) == [a, a-1, a, a]
    u, v, p, t = (number(word, b) for word in (U, V, P, Q))
    C, D = b**(a-1), b**a
    digits, scalars = [], []
    d, e, c = 726, 0, 0
    for _ in range(1860):
        digits.append(d)
        scalars.append(2*d+4*e-c)
        d, e, c = 1453*(1+c)-e-(d+1)//2, c, 1-d % 2
    assert U == [1]+digits[::-1]+[1452]
    assert scalars[0] == 1452 and scalars[-1] == 5810
    assert len(set(scalars)) == 1860 and 5810 not in scalars[:-1]
    powers = [pow(-2, exponent, 5819) for exponent in range(2531)]
    assert powers[-1] == 1 and len(set(powers[:-1])) == 2530
    assert powers.index(3) == 668 and 5818 not in powers
    assert a == 2530-668
    assert p == D+C-1-u
    quotient, remainder = divmod(p-u-1, b)
    assert remainder == 0 and 0 <= quotient < C
    assert v == reverse(quotient, b, a-1)
    assert t == v+reverse(u, b, a)
    assert p == u+1+b*reverse(v, b, a-1)
    assert p+reverse(t, b, a)+1 == b*(u+1)
    assert reverse(p, b, a)+reverse(u, b, a) == D
    core_data = family["central_digits_most_first"]
    cores = [core_data[name] for name in ("W", "Z", "F_W", "Y", "final_core")]
    assert list(map(len, cores)) == [15, 16, 16, 17, 17]
    assert cores[-1] == [b-1]+cores[0]+[0]
    for phase in range(4):
        width = len(cores[phase])
        x = number(cores[phase], b)
        rx = number(cores[phase][::-1], b)
        image = x+b*rx+b-1-b**width if phase % 2 == 0 else x+rx+1
        assert image == number(cores[phase+1], b)
        assert 0 <= image < b**len(cores[phase+1])
    fixed = lambda word: ("fixed", word, 0)
    run = lambda digit, offset=0: ("run", digit, offset)
    blocks = []
    for phase in range(4):
        if phase % 2 == 0:
            blocks.append([fixed(U), run(b-1), fixed(cores[phase]), run(0), fixed(V)])
        else:
            blocks.append([fixed(P), run(0, -1), fixed(cores[phase]), run(b-1, -1), fixed(Q)])
    values = [block_polynomial(word, b) for word in blocks]
    reversed_values = [block_polynomial(word, b, True) for word in blocks]
    for phase in range(4):
        assert all(Fraction(c).denominator == 1 for c in values[phase].values())
        assert [values[phase].get(i, 0) for i in (2, 1, 0)] == list(map(int, family["exact_phase_coefficients"][phase]))
        saved = family["polynomial_certificate"]["phases"][phase]
        assert [reversed_values[phase].get(i, 0) for i in (2, 1, 0)] == list(map(Fraction, saved["reverse_coefficients"]))
        target = values[phase+1] if phase < 3 else {i: c*b**i for i, c in values[0].items()}
        assert add(values[phase], reversed_values[phase]) == target
    assert (U[0], V[-1], P[0], Q[-1]) == (1, b-3, b-1, b-2)
    assert U[0] != V[-1] and P[0] != Q[-1]
    seed = U+[b-1]+cores[0]+[0]+V
    assert len(seed) == 3740 and 2*a-1+len(cores[0]) == 3738
    decimal = str(number(seed, b))
    assert decimal == family["seed_k_1"]["decimal_value"] and len(decimal) == 12950
    return {"base": b, "outer_integer_identities": 6, "core_half_steps": 4,
            "outer_scalar_path_states": len(scalars), "outer_modular_order": 2530,
            "literal_value_and_reversal_polynomials": 8, "coefficient_return_identities": 4,
            "all_parameter_domain": "Every integer k >= 1; all variable run lengths are nonnegative.",
            "seed_base_digits": 3740, "seed_decimal_encoding_digits": len(decimal),
            "polynomial_engine_sufficient_threshold": family["polynomial_certificate"]["minimum_original_parameter"]}


def check_minimum_prefix(row):
    b = row["base"]
    starts = sorted(initial_states(b))
    queue = deque((state, 0) for state in starts)
    visited, count, edges_total, best = set(starts), 0, 0, None
    digest = sha256()
    while queue:
        state, depth = queue.popleft()
        if best is not None and 2*depth+1 > best:
            break
        wp, fp, cl, cr, dl, dr, el, er, hl, hr = state
        y = 2*fp+el-b*er
        if cl == cr and dl == dr and 0 <= y < b and 2*y+hl == wp+b*hr:
            best = min(best if best is not None else 2*depth+1, 2*depth+1)
        edges = sorted(independent_edges(b, state))
        digest.update(json.dumps([state, edges], separators=(",", ":")).encode()+b"\n")
        count += 1
        edges_total += len(edges)
        for target, _, _, accepting in edges:
            if accepting:
                best = min(best if best is not None else 2*depth+2, 2*depth+2)
            if target not in visited:
                visited.add(target)
                queue.append((target, depth+1))
    assert (count, edges_total, len(visited), best) == (232, 306, 306, 15)
    assert digest.hexdigest() == row["processed_graph_sha256"]
    assert row["complete_reachable_graph"] is False
    assert row["minimum_core_width_certified"] is True
    return {"initial_states_from_independent_256_carry_oracle": len(starts),
            "processed_states": count, "edges": edges_total, "discovered_states": len(visited),
            "minimum_core_width": best, "full_reachable_graph_claimed": False}


def raw_chain_exists(base, width):
    for initial in range(base**width):
        current = initial
        valid = True
        for length in (width, width+1):
            z = current+base*reverse(current, base, length)+base-1-base**length
            if not 0 <= z < base**(length+1):
                valid = False
                break
            current = z+reverse(z, base, length+1)+1
            if not 0 <= current < base**(length+1):
                valid = False
                break
        if valid and current == (base-1)*base**(width+1)+base*initial:
            return True
    return False


def small_encoding_controls():
    controls = []
    for base in (2, 6, 26):
        for width in (1, 2, 3):
            expected = "sat" if raw_chain_exists(base, width) else "unsat"
            for arithmetic in ("integer", "bitvector"):
                result = solve(core_problem(width, fixed_base=base, arithmetic=arithmetic, timeout_ms=3000))
                assert result["status"] == expected, (base, width, arithmetic, result["status"], expected)
                if expected == "sat":
                    validate_model(result)
                controls.append({"base": base, "width": width, "arithmetic": arithmetic, "status": expected})
    return controls


def check_bindings_and_queries():
    names = ["results/base2906_core_search.json", "results/base2906_shell_family.json",
             "results/base2906_shell_family_validation.json",
             "results/bounded_core_smt_initial_exploration.json",
             "results/bounded_core_smt_followup_exploration.json", "results/bounded_core_smt_validation.json"]
    count = 0
    query_records = json.loads(gzip.decompress((ROOT/"results/bounded_core_smt_queries.json.gz").read_bytes()))
    query_map = {(r["input"], r["row"]): r for r in query_records}
    metadata_fields = ("width", "minimum_base", "maximum_base", "strict_analytic_base_bound",
                       "fixed_base", "excluded_bases", "arithmetic", "bit_width", "timeout_ms")
    query_count = 0
    for name in names:
        data = json.loads((ROOT/name).read_text())
        for source, expected in data.get("sources_sha256", {}).items():
            assert sha256((ROOT/source).read_bytes()).hexdigest() == expected, (name, source)
            count += 1
        if "bounded_core_smt_" in name and "exploration" in name:
            for index, row in enumerate(data["rows"]):
                problem = core_problem(**row["specification"])
                for key in metadata_fields:
                    assert row[key] == problem[key], (name, index, key)
                saved = query_map[name, index]
                assert saved["formula_source"] == problem["smt2"]
                assert saved["formula_sha256"] == sha256(problem["smt2"].encode()).hexdigest()
                query_count += 1
    assert query_count == len(query_records) == 8
    return {"source_bindings_checked": count, "complete_query_metadata_and_formula_bindings": query_count}


def main():
    data = json.loads((ROOT/"results/base2906_shell_family.json").read_text())
    row = json.loads((ROOT/"results/base2906_core_search.json").read_text())["rows"][0]
    discovery = next(r for r in json.loads((ROOT/"results/bounded_core_smt_initial_exploration.json").read_text())["rows"] if r["status"] == "sat")
    tampered = copy.deepcopy(discovery)
    tampered["fixed_base"] = 26
    try:
        validate_model(tampered)
        fixed_base_rejected = False
    except AssertionError:
        fixed_base_rejected = True
    checks = {"literal_family": check_literal_family(data),
              "minimum_width_prefix": check_minimum_prefix(row),
              "small_exact_encoding_controls": small_encoding_controls(),
              "bindings": check_bindings_and_queries(),
              "mismatched_fixed_base_rejected": fixed_base_rejected}
    sources = ["docs/base2906-smt-family.md", "docs/base2906-independent-review.md",
               "lychrelf/bounded_core_smt.py",
               "scripts/certify_base2906_family.py", "scripts/validate_base2906_family.py",
               "scripts/validate_bounded_core_smt.py", "scripts/review_base2906_independent.py",
               "scripts/validate_core_return_automaton.py", "tests/test_base2906_smt_family.py",
               "results/base2906_shell_family.json", "results/base2906_core_search.json",
               "results/bounded_core_smt_queries.json.gz"]
    report = {"status": "independent_mathematical_review_passed", "checks": checks,
              "findings": [{"severity": "low", "status": "resolved" if fixed_base_rejected else "open",
                            "subject": "Positive-model metadata binding",
                            "description": "The original helper accepted a valid base-2906 witness after fixed_base was changed to 26. The owner added full normalized metadata comparison and an explicit fixed-base equality check; the current corruption probe is rejected. The saved discovery had fixed_base=None, so the mathematical construction was unaffected."}],
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "review_document": "docs/base2906-independent-review.md",
              "scope": "The ordinary all-k family and minimum core width are certified in the stated architecture. No literature novelty or base-ten claim is reviewed as established.",
              "limitations": ["The minimum-width BFS is a prefix, not a complete reachable graph.",
                             "Unknown SMT queries imply no exclusion.",
                             "Small solver controls audit encoding implementation; the no-wrap and column-equivalence arguments establish general encoding soundness."]}
    (ROOT/"results/base2906_independent_review.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "checks": checks}, indent=2))


if __name__ == "__main__":
    main()
