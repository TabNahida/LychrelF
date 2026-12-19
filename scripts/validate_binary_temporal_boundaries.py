"""Independent complete audit of fixed-temporal radial certificates.

Imports no package code. It enumerates complete low-digit masks, derives
high masks by parity, and only then enumerates possible high carries.
"""

from collections import deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def direct_edges(overflow, state, leading=False):
    period = len(overflow)
    c, d, k = state
    all_bits = (1 << period)-1
    delta = sum(v << t for t, v in enumerate(overflow))
    result = set()
    for low in range(1 << period):
        next_low = (low >> 1) | ((low & 1) << (period-1))
        high = next_low ^ low ^ c
        if leading and high != all_bits:
            continue
        next_high = (high >> 1) | ((high & 1) << (period-1))
        if next_high & delta != k:
            continue
        next_c = 0
        choices = []
        for t in range(period):
            pair_sum = (low >> t & 1)+(high >> t & 1)
            next_c |= ((pair_sum+(c >> t & 1))//2) << t
            candidates = []
            for q in range(2):
                output = pair_sum+q-2*(d >> t & 1)
                if output not in (0, 1):
                    continue
                if not overflow[t] and output != (next_high >> t & 1):
                    continue
                candidates.append((q, output if overflow[t] else 0))
            choices.append(candidates)
        for choice in product(*choices):
            next_d = sum(q << t for t, (q, _) in enumerate(choice))
            next_k = sum(h << t for t, (_, h) in enumerate(choice))
            result.add(((next_c, next_d, next_k), low, high))
    return result


def reverse_width(value, width):
    return sum((value >> j & 1) << (width-1-j) for j in range(width))


def validate_row(row):
    overflow = row["overflow"]
    period, growth = len(overflow), sum(overflow)
    assert (period, growth) == (row["period"], row["growth"])
    delta = sum(v << t for t, v in enumerate(overflow))
    states = [tuple(item["state"]) for item in row["states"]]
    assert len(states) == len(set(states)) == row["reachable_states"]
    index = {s: i for i, s in enumerate(states)}
    initial = {(index[s], a, z) for s, a, z in direct_edges(overflow, (0, delta, delta), True)}
    assert initial == set(map(tuple, row["initial_edges"]))
    assert len(initial) == len(row["initial_edges"])
    edges = []
    for i, state in enumerate(states):
        assert all(0 <= v < 1 << period for v in state)
        assert state[2] & ~delta == 0
        expected = {(index[s], a, z) for s, a, z in direct_edges(overflow, state)}
        actual = set(map(tuple, row["states"][i]["edges"]))
        assert expected == actual
        assert len(actual) == len(row["states"][i]["edges"])
        edges.append(actual)
    assert sum(map(len, edges)) == row["reachable_edges"]
    reached = {i for i, _, _ in initial}
    pending = deque(reached)
    while pending:
        for target, _, _ in edges[pending.popleft()]:
            if target not in reached:
                reached.add(target)
                pending.append(target)
    assert reached == set(range(len(states))) and row["complete"] is True
    rank_checks = literal_checks = 0
    if row["acyclic"]:
        ranks = row["ranks"]
        assert len(ranks) == len(states) and all(isinstance(r, int) and r >= 1 for r in ranks)
        distances = [0]*len(states)
        for i, _, _ in initial:
            distances[i] = 1
        for source in sorted(range(len(states)), key=ranks.__getitem__):
            for target, _, _ in edges[source]:
                assert ranks[source] < ranks[target]
                distances[target] = max(distances[target], distances[source]+1)
                rank_checks += 1
        assert distances == ranks
        width = max(ranks)
        assert row["maximum_matching_outer_width"] == width
        witness = row["maximum_width_witness"]
        assert witness["width"] == width
        phases = witness["phases_low_high_incoming_carry"]
        assert len(phases) == period
        for t, (low, high, carry) in enumerate(phases):
            assert 0 <= low < 1 << width and 1 << (width-1) <= high < 1 << width
            assert carry in (0, 1)
            bottom = low+reverse_width(high, width)
            top = high+reverse_width(low, width)+carry
            assert top >> width == overflow[t]
            assert (bottom % (1 << width), top >> overflow[t]) == tuple(phases[(t+1) % period][:2])
            literal_checks += 1
    else:
        assert row["ranks"] is None and row["maximum_matching_outer_width"] is None
        assert overflow == [0, 1, 0, 1]
        state = (10, 5, 10)
        assert (index[state], 10, 5) in edges[index[state]]
    return {"period": period, "growth": growth, "overflow": overflow,
            "states_checked": len(states), "edges_checked": sum(map(len, edges)),
            "initial_edges_checked": len(initial),
            "whole_low_masks_enumerated": (len(states)+1)*(1 << period),
            "strict_rank_inequalities_checked": rank_checks,
            "literal_maximum_width_block_steps": literal_checks,
            "maximum_matching_outer_width": row["maximum_matching_outer_width"]}


def check_necklaces(rows, period, growth):
    words = set()
    for word in product((0, 1), repeat=period):
        if sum(word) != growth:
            continue
        if not any(all(word[t] for t in range(parity, period, 2)) for parity in (0, 1)):
            continue
        words.add(min(word[t:]+word[:t] for t in range(period)))
    assert words == {tuple(row["overflow"]) for row in rows if row["period"] == period}
    return len(words)


def positive_literal_check():
    checks = 0
    for copies in (0, 1, 2, 4, 8, 16):
        value = int("101"+"1"*copies+"101"+"0"*copies+"000", 2)
        word = value
        for expected_overflow in (0, 1, 0, 1):
            width = word.bit_length()
            following = word+reverse_width(word, width)
            assert following.bit_length()-width == expected_overflow
            word = following
            checks += 1
        assert word == int("101"+"1"*(copies+1)+"101"+"0"*(copies+1)+"000", 2)
    return checks


def main():
    source = ROOT/"results/binary_temporal_boundaries.json"
    data = json.loads(source.read_text())
    for path, expected in data["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected
    assert data["requested_cases"] == [[8, 6], [10, 6]]
    assert check_necklaces(data["cases"], 8, 6) == 2
    assert check_necklaces(data["cases"], 10, 6) == 1
    summaries = [validate_row(row) for row in data["cases"]]
    positive = validate_row(data["positive_control"])
    assert [s["maximum_matching_outer_width"] for s in summaries] == [6, 6, 8]
    report = {"status": "independently_verified",
              "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "validator_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "summaries": summaries, "positive_control": positive,
              "positive_literal_steps_checked": positive_literal_check(),
              "totals": {key: sum(s[key] for s in summaries+[positive]) for key in
                         ("states_checked", "edges_checked", "initial_edges_checked",
                          "whole_low_masks_enumerated", "strict_rank_inequalities_checked",
                          "literal_maximum_width_block_steps")},
              "method": "Whole low-mask enumeration, parity-derived high masks, independent carry choices, full reachability, strict ranks, and original exterior block arithmetic."}
    (ROOT/"results/binary_temporal_boundaries_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report["totals"]))


if __name__ == "__main__":
    main()
