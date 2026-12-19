"""Supplement the periodic-bulk review with targeted all-base formula checks.

This does not enumerate any complete graph. Closed-form width-two
transitions are compared with the implementation at selected large,
odd, even, and carry-threshold inputs.
"""

from hashlib import sha256
import json
from pathlib import Path
from random import Random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.periodic_bulk import bulk_successors, is_constant_state


def formula_edges(base, state):
    low, high = state
    s0, s1 = low[0]+high[0], low[1]+high[1]
    total, modulus = s0+base*s1, base*base-1
    outputs = []
    if total == modulus:
        assert s0 == s1 == base-1
        for c0 in (0, 1):
            for d0 in (0, 1):
                outputs.append(((base-1 if not c0 else 0,)*2,
                                (base-1 if not d0 else 0,)*2, c0, d0))
    else:
        c0 = int(total > modulus)
        value = total-modulus*c0
        word = value % base, value//base
        c1 = (s0+c0)//base
        outputs.append((word, word, c0, c1))
    return {(state, (low, high if not overflow else high[::-1]), overflow, (c0, d0))
            for low, high, c0, d0 in outputs for overflow in (0, 1)}


def main():
    random = Random(241019)
    bases = (2, 3, 17, 32, 127, 128, 1286, 1000003)
    states_checked = transitions = absorption_edges = critical_cases = residue_cases = 0
    per_base = []
    for base in bases:
        states = {
            ((0, 0), (0, 0)), ((base-1, base-1), (base-1, base-1)),
            ((0, 0), (base-1, base-1)), ((base-1, base-1), (0, 0)),
            ((0, base-1), (base-1, 0)), ((base-1, 0), (0, base-1)),
            ((0, base-1), (base-2, 0)), ((0, base-1), (base-1, 1)),
        }
        for _ in range(80):
            states.add((tuple(random.randrange(base) for _ in range(2)),
                        tuple(random.randrange(base) for _ in range(2))))
        if base % 2:
            states.add((((base-1)//2,)*2, ((base-1)//2,)*2))
        for state in states:
            expected = formula_edges(base, state)
            actual = set(bulk_successors(base, state))
            assert actual == expected
            critical_cases += int(all(a+b == base-1 for a, b in zip(*state)))
            for edge in actual:
                if edge[2]:
                    following = bulk_successors(base, edge[1])
                    assert all(is_constant_state(next_edge[1]) for next_edge in following)
                    absorption_edges += len(following)
            states_checked += 1
            transitions += len(actual)
        modulus, odd, power_two = base*base-1, base*base-1, 1
        while odd % 2 == 0:
            odd //= 2
            power_two *= 2
        choices = set(range(1, min(odd, 12)))
        if odd > 1:
            choices.update(random.randrange(1, odd) for _ in range(60))
        for j in choices:
            x = j*power_two
            word = x % base, x//base
            next_x = 2*x % modulus
            next_word = next_x % base, next_x//base
            assert next_x > 0 and next_x % power_two == 0
            targets = {e[1] for e in bulk_successors(base, (word, word)) if e[2] == 0}
            assert targets == {(next_word, next_word)}
            assert (len(set(word)) == 1) == (len(set(next_word)) == 1)
            residue_cases += 1
        per_base.append({"base": base, "sampled_states": len(states),
                         "sampled_periodic_residues": len(choices),
                         "odd_part_b_squared_minus_one": odd})
    result = {"status": "independent_conceptual_review_and_targeted_checks_passed",
              "review_document": "docs/periodic-bulk-review.md",
              "implementation_sha256": sha256((ROOT/"lychrelf/periodic_bulk.py").read_bytes()).hexdigest(),
              "sampled_states_checked": states_checked, "exact_labelled_transitions_checked": transitions,
              "post_overflow_successor_edges_checked": absorption_edges,
              "all_complementary_sum_cases_checked": critical_cases,
              "periodic_residue_successors_checked": residue_cases,
              "complete_graphs_enumerated": 0, "per_base": per_base}
    target = ROOT/"results/periodic_bulk_review.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
