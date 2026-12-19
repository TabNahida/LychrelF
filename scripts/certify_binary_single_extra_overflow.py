#!/usr/bin/env python3
"""Finite seed certificate and regression checks for the all-k pulse theorem.

The unbounded argument is in docs/binary-single-extra-overflow.md. This
script proves the finite relation identities used there; bounded checks
of the analytic lemmas are explicitly labelled as regression evidence.
"""

from fractions import Fraction
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_overflow_schedule import component_certificate
from lychrelf.exterior_block_lift import block_transition
from scripts.validate_binary_overflow_schedules import verify_record


def compose(first, second):
    """Chronological relation composition, with all intermediate states."""
    return {(source, target) for source, middle in first
            for start, target in second if start == middle}


def produce_seed():
    states = [(x, y) for x in range(0, 8, 2) for y in range(4, 8)]
    index = {state: i for i, state in enumerate(states)}

    def pair(first_delta):
        result = set()
        for source, state in enumerate(states):
            for h0 in (0, 1):
                _, middle, delta, _ = block_transition(2, 3, state, h0)
                if delta != first_delta:
                    continue
                for h1 in (0, 1):
                    _, target, delta, _ = block_transition(2, 3, middle, h1)
                    if delta == 1:
                        result.add((source, index[target]))
        return result

    a, d = pair(0), pair(1)
    powers = [a]
    for _ in range(3):
        powers.append(compose(powers[-1], a))
    pulse = [compose(d, powers[k-1]) for k in (2, 3)]
    cyclic = [component_certificate(16, sorted(edges))[2] for edges in pulse]
    return {"width": 3, "states": states, "A": sorted(a), "D": sorted(d),
            "A_powers_1_through_4": [sorted(edges) for edges in powers],
            "DA2": sorted(pulse[0]), "DA3": sorted(pulse[1]),
            "pulse_cyclic_indices": cyclic}


def reverse_bits(value, width):
    """Scalar positional reversal, independent of production transitions."""
    return sum(((value >> j) & 1) << (width-1-j) for j in range(width))


def scalar_step(width, state, carry):
    modulus = 1 << width
    x, y = state
    total = y+reverse_bits(x, width)+carry
    delta = int(total >= modulus)
    return ((x+reverse_bits(y, width)) % modulus, total >> delta), delta


def verify_seed(record):
    """Reconstruct all edges, powers, and cycles without producer routines."""
    states = [(x, y) for x in (0, 2, 4, 6) for y in (4, 5, 6, 7)]
    assert record["width"] == 3
    assert [tuple(state) for state in record["states"]] == states
    index = {state: i for i, state in enumerate(states)}
    relations = {}
    for name, first_delta in (("A", 0), ("D", 1)):
        expected = set()
        for source, state in enumerate(states):
            for h0 in (0, 1):
                middle, delta0 = scalar_step(3, state, h0)
                for h1 in (0, 1):
                    target, delta1 = scalar_step(3, middle, h1)
                    if (delta0, delta1) == (first_delta, 1):
                        expected.add((source, index[target]))
        assert [tuple(edge) for edge in record[name]] == sorted(expected)
        relations[name] = expected

    # Boolean matrix multiplication uses a different implementation from
    # the producer's set join and keeps all paths, not only exact returns.
    def multiply(left, right):
        return {(s, t) for s in range(16) for t in range(16)
                if any((s, j) in left and (j, t) in right for j in range(16))}

    powers = [relations["A"]]
    for _ in range(3):
        powers.append(multiply(powers[-1], relations["A"]))
    assert [[tuple(edge) for edge in edges]
            for edges in record["A_powers_1_through_4"]] == [sorted(p) for p in powers]
    assert powers[2] == powers[3]

    counts = []
    for position, exponent in enumerate((2, 3)):
        relation = multiply(relations["D"], powers[exponent-1])
        assert [tuple(edge) for edge in record[f"DA{exponent}"]] == sorted(relation)
        reach = [[(s, t) in relation for t in range(16)] for s in range(16)]
        for middle in range(16):
            for source in range(16):
                for target in range(16):
                    reach[source][target] |= reach[source][middle] and reach[middle][target]
        cyclic = [i for i in range(16) if reach[i][i]]
        assert record["pulse_cyclic_indices"][position] == cyclic == [index[(2, 5)]]
        counts.append(len(relation))
    return {"states": 16, "A_edges": len(relations["A"]),
            "D_edges": len(relations["D"]), "pulse_edges_k2_k3": counts,
            "stabilization": "A^4 = A^3; hence A^k = A^3 for every k >= 3",
            "unique_pulse_cyclic_state": [2, 5]}


def check_compulsory_bound(maximum_width=8):
    count = 0
    for width in range(2, maximum_width+1):
        modulus = 1 << width
        reversals = [reverse_bits(x, width) for x in range(modulus)]
        for x in range(1, modulus, 2):
            for y in range(modulus//2, modulus):
                low = (x+reversals[y]) % modulus
                for carry in (0, 1):
                    top = y+reversals[x]+carry
                    assert top >= modulus
                    assert top//2+reversals[low] >= 3*modulus//4-1
                    count += 1
    return {"maximum_width": maximum_width, "complete_step_checks": count,
            "scope": "Bounded regression; the all-width proof is Lemma 1."}


def complete_pair_predecessors(width, target):
    """Invert both complete local steps without assuming the lemma formula."""
    modulus = 1 << width
    reversals = [reverse_bits(x, width) for x in range(modulus)]

    @lru_cache(None)
    def inverse(state, delta):
        low, high = state
        result = set()
        for x in range((low & 1) ^ 1, modulus, 2):
            for low_carry in (0, 1):
                ry = low+low_carry*modulus-x
                if not 0 <= ry < modulus:
                    continue
                y = reversals[ry]
                if y < modulus//2:
                    continue
                for high_carry in (0, 1):
                    total = y+reversals[x]+high_carry
                    if int(total >= modulus) == delta and total >> delta == high:
                        result.add((x, y))
        return frozenset(result)

    return {source for middle in inverse(tuple(target), 1) for source in inverse(middle, 0)}


def check_inverse_lemma(maximum_width=12):
    checks, predecessors = 0, 0
    for width in range(4, maximum_width+1):
        modulus = 1 << width
        for a in (0, 1):
            for z in (0, 1):
                target = ((1+a)*modulus//2-6, 3*modulus//4-2+z)
                observed = complete_pair_predecessors(width, target)
                good = (a, z) == (1, 1)
                limit = modulus if good else modulus//2
                level = 3*modulus//4-1 if good else 3*modulus//4-2
                expected = {(x, level-reverse_bits(x, width)) for x in range(0, limit, 4)}
                assert observed == expected, (width, a, z)
                checks += 1
                predecessors += len(observed)
    return {"minimum_width": 4, "maximum_width": maximum_width,
            "complete_predecessor_sets": checks, "predecessor_states": predecessors,
            "scope": "Bounded regression; the all-width proof is Lemma 2."}


def eventually_one_value(negative_integer):
    """Exact real digit value of a negative integer's 2-adic bit word."""
    assert negative_integer < 0
    width = (-negative_integer).bit_length()
    residue = negative_integer % (1 << width)
    return Fraction(reverse_bits(residue, width)+1, 1 << width)


def check_word_formulas(maximum_exponent=32):
    assert eventually_one_value(-6) == Fraction(3, 8)
    assert eventually_one_value(-3) == Fraction(3, 4)
    assert eventually_one_value(-9) == Fraction(15, 16)
    assert eventually_one_value(-15) == Fraction(9, 16)
    assert (eventually_one_value(-6)+eventually_one_value(-3))/2 == eventually_one_value(-15)
    assert (eventually_one_value(-9)+eventually_one_value(-15))/2 == eventually_one_value(-3)
    for exponent in range(3, maximum_exponent+1):
        x = -3*(1 << exponent)
        middle_x, middle_z = -3*((1 << exponent)+1), -3*((1 << exponent)-1)
        assert x-3 == middle_x
        assert middle_x+middle_z == 2*x
        assert eventually_one_value(x) == Fraction(3, 1 << (exponent+2))
        assert eventually_one_value(middle_x) == Fraction(3, 4)-Fraction(3, 1 << (exponent+2))
        assert eventually_one_value(middle_z) == Fraction(3, 4)+Fraction(3, 1 << (exponent+2))
        assert eventually_one_value(x)+eventually_one_value(-3) == eventually_one_value(middle_z) < 1
        assert (eventually_one_value(middle_x)+eventually_one_value(middle_z))/2 == Fraction(3, 4)
    return {"exponents_checked": [3, maximum_exponent],
            "scope": "Exact rational regression; the parameterized derivation is Section 7."}


def verify_small_cases():
    path = ROOT/"results/binary_overflow_schedules.json.gz"
    payload = json.loads(gzip.decompress(path.read_bytes()))
    result = []
    for word, empty_width in (((1,), 3), ((0, 1, 1, 1), 7)):
        record = next(r for r in payload["schedules"] if tuple(r["overflow"]) == word)
        record["overflow"] = tuple(record["overflow"])
        for layer in record["layers"]:
            layer["states"] = [tuple(state) for state in layer["states"]]
            layer["edges"] = [tuple(edge) for edge in layer["edges"]]
        states, edges = verify_record(record, expected_empty=True)
        assert record["layers"][-1]["width"] == empty_width
        result.append({"word": word, "empty_width": empty_width,
                       "candidate_states": states, "candidate_edges": edges})
    return {"certificate": str(path.relative_to(ROOT)),
            "certificate_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            "cases": result}


def main():
    seed = produce_seed()
    validation = verify_seed(seed)
    sources = ("scripts/certify_binary_single_extra_overflow.py",
               "scripts/validate_binary_overflow_schedules.py",
               "lychrelf/binary_overflow_schedule.py", "lychrelf/exterior_block_lift.py")
    record = {"schema": 1,
              "theorem": "For all k >= 0, the eventually repeated binary overflow word 11(01)^k is impossible.",
              "analytic_proof": "docs/binary-single-extra-overflow.md",
              "source_sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "seed_certificate": seed, "seed_validation": validation,
              "small_case_validation": verify_small_cases(),
              "bounded_lemma_regressions": {"compulsory_bound": check_compulsory_bound(),
                                            "inverse_pair": check_inverse_lemma(),
                                            "word_formulas": check_word_formulas()}}
    output = ROOT/"results/binary_single_extra_overflow.json"
    output.write_text(json.dumps(record, indent=2)+"\n")
    print(json.dumps({"status": "passed", "output": str(output.relative_to(ROOT)),
                      "seed": validation, "regressions": record["bounded_lemma_regressions"]}, indent=2))


if __name__ == "__main__":
    main()
