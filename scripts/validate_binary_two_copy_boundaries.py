"""Independent whole-graph audit using consecutive temporal low digits.

No package implementation is imported. A temporal low-bit pair determines
the high digit by low-column parity; next-low-bit choices impose all high
equations. Carry products are expanded only after temporal closure.
"""

from collections import deque
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def independent_targets(word, state, leading=False):
    period = len(word)
    c, d, k = state
    answers = set()
    for first, second in product((0, 1), repeat=2):
        pending = [(0, first, second, 0, ())]
        while pending:
            t, a, following_a, next_c, options = pending.pop()
            if t == period:
                if (a, following_a) != (first, second):
                    continue
                for chosen in product(*options):
                    next_d = sum(pair[0] << j for j, pair in enumerate(chosen))
                    next_k = sum(pair[1] << j for j, pair in enumerate(chosen))
                    answers.add((next_c, next_d, next_k))
                continue
            high = a ^ following_a ^ (c >> t & 1)
            if leading and high != 1:
                continue
            pair_sum = a+high
            carry = (pair_sum+(c >> t & 1))//2
            for after_a in (0, 1):
                following_high = following_a ^ after_a ^ (c >> ((t+1) % period) & 1)
                if word[t] and following_high != (k >> t & 1):
                    continue
                choices = []
                for incoming_high in (0, 1):
                    output = pair_sum+incoming_high-2*(d >> t & 1)
                    if output in (0, 1) and (word[t] or output == following_high):
                        choices.append((incoming_high, output if word[t] else 0))
                if choices:
                    pending.append((t+1, following_a, after_a, next_c | carry << t,
                                    options+(tuple(choices),)))
    return answers


def rotations_of(word):
    return [shift for shift in range(len(word))
            if all(word[t] == word[(t+shift) % len(word)] for t in range(len(word)))]


def canonical(state, period, rotations):
    if len(rotations) == 1:
        return tuple(state)
    return min(tuple(sum(((value >> ((t+shift) % period)) & 1) << t
                         for t in range(period)) for value in state) for shift in rotations)


def check_case(case):
    word = case["overflow"]
    period = len(word)
    delta = sum(v << t for t, v in enumerate(word))
    assert (period, sum(word)) == (case["period"], case["growth"])
    rotations = rotations_of(word)
    assert rotations == case["symmetry_rotations"]
    rows = case["rows"]
    assert case["status"] in ("complete_acyclic", "complete_cyclic")
    assert case["stopping_reason"] is None and case["unexpanded_states"] == 0
    assert len(rows) == case["discovered_states"] == case["expanded_states"]
    for previous, following in zip(rows, rows[1:]):
        assert previous[:3] < following[:3]
    expected_initial = {canonical(s, period, rotations)
                        for s in independent_targets(word, (0, delta, delta), leading=True)}
    initials = case["initial_states"]
    assert initials == sorted(set(initials))
    assert expected_initial == {tuple(rows[i][:3]) for i in initials}
    total_edges = 0
    for i, row in enumerate(rows):
        state, rank, targets = tuple(row[:3]), row[3], row[4]
        assert all(type(v) is int and 0 <= v < 1 << period for v in state)
        assert state[2] & ~delta == 0
        assert state == canonical(state, period, rotations)
        assert targets == sorted(set(targets)) and all(0 <= t < len(rows) for t in targets)
        expected = {canonical(s, period, rotations) for s in independent_targets(word, state)}
        assert expected == {tuple(rows[t][:3]) for t in targets}, (period, i)
        total_edges += len(targets)
        if case["status"] == "complete_acyclic":
            assert isinstance(rank, int) and rank >= 1
            for t in targets:
                assert rank < rows[t][3]
    assert total_edges == case["edges"]
    reached = bytearray(len(rows))
    pending = deque(initials)
    for i in initials:
        reached[i] = 1
    while pending:
        for t in rows[pending.popleft()][4]:
            if not reached[t]:
                reached[t] = 1
                pending.append(t)
    assert all(reached)
    if case["status"] == "complete_acyclic":
        distances = [0]*len(rows)
        for i in initials:
            distances[i] = 1
        for i in sorted(range(len(rows)), key=lambda i: rows[i][3]):
            for t in rows[i][4]:
                distances[t] = max(distances[t], distances[i]+1)
        assert distances == [row[3] for row in rows]
        assert max(distances) == case["maximum_matching_outer_width"]
    else:
        assert word == [0, 1, 0, 1]
        assert any(row[:3] == [10, 5, 10] and i in row[4] for i, row in enumerate(rows))
    return {"period": period, "growth": sum(word), "overflow": word,
            "symmetry_rotations": rotations, "states_checked": len(rows),
            "distinct_target_edges_checked": total_edges, "initial_states_checked": len(initials),
            "strict_rank_checks": total_edges if case["status"] == "complete_acyclic" else 0,
            "maximum_matching_outer_width": case["maximum_matching_outer_width"]}


def check_overflow_coverage(cases, period, growth):
    even = sum(1 << t for t in range(0, period, 2))
    odd = even << 1
    necklaces = set()
    for bits in range(1 << period):
        if bits.bit_count() != growth or not (bits & even == even or bits & odd == odd):
            continue
        word = tuple((bits >> t) & 1 for t in range(period))
        necklaces.add(min(word[t:]+word[:t] for t in range(period)))
    saved = [tuple(row["overflow"]) for row in cases if row["period"] == period]
    assert len(saved) == len(set(saved)) and set(saved) == necklaces
    return len(necklaces)


def main():
    source = ROOT/"results/binary_two_copy_boundaries.json.gz"
    data = json.loads(gzip.decompress(source.read_bytes()))
    for name, digest in data["sources_sha256"].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    assert data["requested_periods"] == [16, 18, 20, 22] and data["requested_growth"] == 12
    coverage = {p: check_overflow_coverage(data["cases"], p, 12) for p in data["requested_periods"]}
    assert coverage == {16: 10, 18: 10, 20: 5, 22: 1}
    summaries = []
    for case in data["cases"]:
        assert case["status"] == "complete_acyclic"
        summaries.append(check_case(case))
        print(json.dumps(summaries[-1]), flush=True)
    control = check_case(data["positive_control"])
    report = {"status": "independent_complete_two_copy_exclusion_audit_passed",
              "source_sha256": sha256(source.read_bytes()).hexdigest(),
              "validator_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "overflow_necklace_counts": coverage, "summaries": summaries,
              "positive_control": control,
              "totals": {key: sum(row[key] for row in summaries) for key in
                         ("states_checked", "distinct_target_edges_checked", "initial_states_checked", "strict_rank_checks")},
              "method": "Independent temporal low-bit-pair enumeration, digit parity, all carry products, rotation canonicalization, full reachability, and every strict rank inequality."}
    (ROOT/"results/binary_two_copy_boundary_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report["totals"]))


if __name__ == "__main__":
    main()
