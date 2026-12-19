"""Supplement the period-twenty certificate with focused independent checks.

The infinite claims are reviewed in docs/exterior-block-period-twenty-review.md.
These finite checks exercise projection, exact-period pruning, and insertion
class consistency without reusing the affine candidate construction.
"""

from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.exterior_block_lift import period_edge_core


def fixed_digits(value, base, width):
    answer = []
    for _ in range(width):
        value, digit = divmod(value, base)
        answer.append(digit)
    assert value == 0
    return answer


def from_low_digits(digits, base):
    answer = 0
    for digit in reversed(digits):
        answer = base*answer+digit
    return answer


def literal_transition(base, width, state, high_carry):
    low, high = state
    low_digits = fixed_digits(low, base, width)
    high_digits = fixed_digits(high, base, width)
    low_output = []
    carry = 0
    for x, y in zip(low_digits, reversed(high_digits)):
        carry, digit = divmod(x+y+carry, base)
        low_output.append(digit)
    high_output = []
    carry = high_carry
    for y, x in zip(high_digits, reversed(low_digits)):
        carry, digit = divmod(y+x+carry, base)
        high_output.append(digit)
    overflow = carry
    if overflow:
        high_output = high_output[1:]+[overflow]
    return (from_low_digits(low_output, base),
            from_low_digits(high_output, base)), overflow


def projection_review():
    count = 0
    for base in range(2, 8):
        for old_width in (1, 2):
            old_modulus = base**old_width
            for low in range(base*old_modulus):
                for high in range(old_modulus, base*old_modulus):
                    parent = low % old_modulus, high//base
                    u, v = low//old_modulus, high % base
                    for carry in (0, 1):
                        target, overflow = literal_transition(
                            base, old_width+1, (low, high), carry)
                        projected_target = target[0] % old_modulus, target[1]//base
                        old_target, old_overflow = literal_transition(
                            base, old_width, parent, (u+v+carry)//base)
                        assert projected_target == old_target
                        assert overflow == old_overflow
                        count += 1
    return count


def pruning_review():
    count = 0
    for size in (1, 2, 3):
        pairs = [(i, j) for i in range(size) for j in range(size)]
        for mask in range(1 << len(pairs)):
            selected = [edge for i, edge in enumerate(pairs) if mask >> i & 1]
            # Parallel labels must survive together whenever their endpoints do.
            edges = [(i, j, (i+j) % 2, h)
                     for i, j in selected for h in (0, 1)]
            outgoing = {i: [j for u, j in selected if u == i] for i in range(size)}
            for period in range(1, 7):
                used_pairs = set()
                for start in range(size):
                    pending = [(start, ())]
                    while pending:
                        vertex, path = pending.pop()
                        if len(path) == period:
                            if vertex == start:
                                used_pairs.update(path)
                            continue
                        pending.extend((target, path+((vertex, target),))
                                       for target in outgoing[vertex])
                expected = {edge for edge in edges if edge[:2] in used_pairs}
                vertices, retained = period_edge_core(range(size), edges, period)
                assert set(retained) == expected
                assert vertices == {v for edge in expected for v in edge[:2]}
                count += 1
    return count


def insertion_review(data):
    graph = data["graphs"][11]
    states = set(map(tuple, graph["states"]))
    edges = {(tuple(s), tuple(t), d, h) for s, t, d, h in graph["edges"]}
    classes = {(row["low_prefix_value"], row["high_prefix_value"]):
               (row["low_inserted_digit"], row["high_inserted_digit"])
               for row in data["symbolic_insertion_induction"]["outer_prefix_classes"]}
    def pair(state):
        return classes[state[0] % 6**6, state[1]//6**6]
    def embed(state, n):
        inserted = []
        for value, digit in zip(state, pair(state)):
            digits = fixed_digits(value, 6, 12)
            inserted.append(from_low_digits(digits[:6]+[digit]*n+digits[6:], 6))
        return tuple(inserted)
    insertion_states = insertion_edges = class_checks = 0
    for n in (1, 2):
        row = data["graphs"][11+n]
        mapping = {s: embed(s, n) for s in states}
        expected_states = set(map(tuple, row["states"]))
        assert len(set(mapping.values())) == len(states)
        assert set(mapping.values()) == expected_states
        assert {(mapping[s], mapping[t], d, h) for s, t, d, h in edges} == {
            (tuple(s), tuple(t), d, h) for s, t, d, h in row["edges"]}
        insertion_states += len(states)
        insertion_edges += len(edges)
        if n == 1:
            for ancestor, child in mapping.items():
                projected_parent = child[0] % 6**12, child[1]//6
                assert projected_parent in states
                assert pair(projected_parent) == pair(ancestor)
                class_checks += 1
    return insertion_states, insertion_edges, class_checks


def main():
    source = ROOT/"results/exterior_block_twenty_certificate.json"
    data = json.loads(source.read_text())
    audit = json.loads((ROOT/"results/exterior_block_twenty_validation.json").read_text())
    source_hash = sha256(source.read_bytes()).hexdigest()
    assert audit["source_sha256"] == source_hash
    assert audit["status"] == "independent_period_twenty_block_induction_audit_passed"
    projection_checks = projection_review()
    pruning_checks = pruning_review()
    states, edges, classes = insertion_review(data)
    result = {
        "status": "period_twenty_mathematical_review_and_supplementary_checks_passed",
        "source_sha256": source_hash,
        "literal_column_projection_checks": projection_checks,
        "all_small_graph_period_pruning_comparisons": pruning_checks,
        "literal_insertion_states_checked": states,
        "literal_insertion_edges_checked": edges,
        "retained_ancestor_insertion_class_checks": classes,
        "existing_affine_audit_matches_source": True,
        "review_document": "docs/exterior-block-period-twenty-review.md",
        "scope": "Mathematical review of projection, exact closed-walk pruning, affine separation, insertion consistency, and arbitrary finite boundaries; supplementary finite checks do not replace the symbolic induction.",
    }
    (ROOT/"results/exterior_block_twenty_review.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
