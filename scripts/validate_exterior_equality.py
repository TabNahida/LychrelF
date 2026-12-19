"""Independently compare the return-atom grammar with complete critical walks."""

from collections import Counter, deque
from hashlib import sha256
import json
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def main():
    source = ROOT/"results/exterior_equality_language.json"
    data = json.loads(source.read_text())
    graph = data["critical_graph"]
    bound = graph["bound"]
    assert bound["base"] == 6 and (bound["growth_coefficient"], bound["period_coefficient"]) == (-2, 1)
    potential = {tuple(row["state"]): row["value"] for row in bound["potentials"]}
    tight = set()
    for low in range(6):
        for high in range(1, 6):
            for carry in (0, 1):
                total = low+high
                overflow = int(total+carry >= 6)
                target = (total % 6, 1 if overflow else total+carry)
                slack = 1-2*overflow+potential[low, high]-potential[target]
                assert slack >= 0
                if not slack:
                    tight.add(((low, high), target, overflow, carry))
    def edge_key(edge):
        return (tuple(edge["source"]), tuple(edge["target"]), edge["overflow"], edge["interior_high_carry"])
    assert set(map(edge_key, graph["zero_reduced_cost_edges"])) == tight
    outgoing = {state: set() for state in potential}
    for left, right, overflow, carry in tight:
        outgoing[left].add(right)
    # Breadth-first reachability independently identifies cycle edges.
    reach = {}
    for start in potential:
        reached, pending = {start}, deque([start])
        while pending:
            for target in outgoing[pending.popleft()]:
                if target not in reached:
                    reached.add(target)
                    pending.append(target)
        reach[start] = reached
    cyclic = {edge for edge in tight if edge[0] in reach[edge[1]]}
    assert len(tight) == 30 and len(cyclic) == graph["cyclic_edge_count"] == 17
    assert {edge_key(edge) for component in graph["cyclic_components"] for edge in component["edges"]} == cyclic
    assert sorted(len(component["states"]) for component in graph["cyclic_components"]) == [2, 8]
    for component in graph["cyclic_components"]:
        states = set(map(tuple, component["states"]))
        assert all(right in reach[left] and left in reach[right] for left in states for right in states)
    # Enumerate all length-twenty closed overflow words directly in the
    # critical graph, without invoking or assuming the return-atom grammar.
    labelled = {state: set() for state in potential}
    for left, right, overflow, carry in cyclic:
        labelled[left].add((right, overflow))
    words = set()
    for start in potential:
        frontier = {(start, ())}
        for _ in range(20):
            frontier = {(target, word+(overflow,)) for state, word in frontier
                        for target, overflow in labelled[state]}
        words.update(word for state, word in frontier if state == start)
    assert len(words) == 886
    language = data["period_twenty_language"]
    anchor_words = set()
    counts = Counter()
    for row in language["anchored_words"]:
        word = ()
        for a, t in row["atoms"]:
            assert a in (0, 1) and isinstance(t, int) and t >= 0
            word += (0,)+(0, 1)*a+(0,)+(0, 1)*t+(1, 1)
        assert word == tuple(row["word"]) and len(word) == 20
        anchor_words.add(word)
        counts[len(row["atoms"])] += 1
    formula_counts = {m: sum(comb(m, r)*comb(9-m-r, m-1)
                            for r in range(min(m, 10-2*m)+1)) for m in range(1, 6)}
    assert counts == Counter(formula_counts) == Counter({1: 2, 2: 24, 3: 66, 4: 32, 5: 1})
    assert len(anchor_words) == len(language["anchored_words"]) == language["anchored_word_count"] == 125
    from_grammar = {word[i:]+word[:i] for word in anchor_words for i in range(20)}
    from_grammar.update({(0, 1)*10, (1, 0)*10})
    assert from_grammar == words
    representatives = {min(word[i:]+word[:i] for i in (0, 4, 8, 12, 16)) for word in words}
    assert len(representatives) == language["bulk_preserving_representative_count"] == 182
    assert {tuple(row["word"]) for row in language["representatives"]} == representatives
    period_counts = Counter()
    for row in language["representatives"]:
        word = tuple(row["word"])
        period = next(n for n in range(1, 21) if 20 % n == 0 and word[:n]*(20//n) == word)
        assert row["primitive_overflow_period"] == period
        period_counts[period] += 1
        witness = row["witness"]
        if witness["kind"] == "alternating":
            assert word in {(0, 1)*10, (1, 0)*10}
        else:
            anchor = ()
            for a, t in witness["atoms"]:
                anchor += (0,)+(0, 1)*a+(0,)+(0, 1)*t+(1, 1)
            assert anchor == tuple(witness["anchor_word"])
            shift = witness["rotation_from_anchor"]
            assert word == anchor[shift:]+anchor[:shift]
    assert period_counts == Counter({20: 168, 10: 8, 4: 4, 2: 2})
    necklaces = {min(word[i:]+word[:i] for i in range(20)) for word in words}
    assert len(necklaces) == language["unrestricted_rotation_class_count"] == 48
    result = {
        "status": "independent_exterior_equality_grammar_audit_passed",
        "source_sha256": sha256(source.read_bytes()).hexdigest(),
        "zero_reduced_cost_edges": 30, "edges_in_cyclic_components": 17,
        "cyclic_component_state_counts": [8, 2],
        "independently_enumerated_period_twenty_words": len(words),
        "anchored_atom_words": len(anchor_words),
        "bulk_preserving_representatives": len(representatives),
        "unrestricted_cyclic_necklaces": len(necklaces),
        "primitive_overflow_period_counts": dict(period_counts),
        "full_interior_carry_graph_expansions": 0,
        "proof_document": "docs/exterior-equality-language.md",
        "scope": "Exact period-twenty endpoint language at growth ten; interior closure remains unresolved."}
    target = ROOT/"results/exterior_equality_language_validation.json"
    target.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
