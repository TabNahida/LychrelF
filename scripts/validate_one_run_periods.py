"""Independently audit saved one-run period graphs and their positive control.

No graph-generator functions are imported. Whole high-carry bit vectors
and the first low digit are enumerated, then ordinary integer column
equations are evaluated in phase order. Exact fixed-word polynomial
identities and scalar digit reversal separately check every found family.
"""

import argparse
from collections import deque
from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def direct_edges(base, overflow, state, first_layer=False):
    period = len(overflow)
    low, high = state[:period], state[period:2*period]
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    buffer = dict(zip(anchors, state[2*period:]))
    result = set()
    for high_in in product((0, 1), repeat=period):
        for first_low in range(base):
            x, y = first_low, buffer[0]
            xs, ys, cs, outputs = [], [], [], []
            for i in range(period):
                if not 0 <= x < base or not int(first_layer) <= y < base:
                    break
                xs.append(x)
                ys.append(y)
                c_next, low_output = divmod(x+y+low[i], base)
                high_output = x+y+high_in[i]-base*high[i]
                if not 0 <= high_output < base:
                    break
                cs.append(c_next)
                outputs.append(high_output)
                x = low_output
                y = buffer[(i+1) % period] if overflow[i] else high_output
            else:
                if x == first_low:
                    target = tuple(cs)+high_in+tuple(outputs[(i-1) % period] for i in anchors)
                    mask = sum(int(a != b) << i for i, (a, b) in enumerate(zip(xs, ys)))
                    result.add((target, mask, tuple(xs), tuple(ys)))
    return result


def edge_key(edge):
    return (tuple(edge["target_state"]), edge["mismatch_mask"],
            tuple(edge["low_digits"]), tuple(edge["high_digits"]))


def value(word, base):
    number = 0
    for digit in word:
        number = base*number+digit
    return number


def reverse(number, base):
    result = 0
    while number:
        number, digit = divmod(number, base)
        result = base*result+digit
    return result


def validate_family(report, counts):
    base, period = report["base"], report["period"]
    family = report["family"]
    phases = family["phases"]
    width = family["boundary_pair_width"]
    growth = sum(report["overflow_pattern"])
    assert family["parameter_growth"] == growth
    offset = 0
    coefficients, reversals = [], []
    for i, phase in enumerate(phases):
        prefix, suffix = phase["prefix_digits_most_first"], phase["suffix_digits_most_first"]
        assert len(prefix) == len(suffix) == width
        assert prefix[0] > 0 and prefix != suffix[::-1]
        digit = phase["bulk_digit"]
        assert digit == report["bulk_digits"][i]
        assert phase["run_length"] == {"parameter_coefficient": 1, "constant": offset}
        alpha = Fraction(digit, base-1)
        a, c = ((value(prefix, base)+alpha)*base**(width+offset),
                value(suffix, base)-alpha*base**width)
        ar, cr = ((value(suffix[::-1], base)+alpha)*base**(width+offset),
                  value(prefix[::-1], base)-alpha*base**width)
        assert tuple(map(Fraction, phase["coefficients"])) == (a, c)
        assert tuple(map(Fraction, phase["reverse_coefficients"])) == (ar, cr)
        coefficients.append((a, c))
        reversals.append((ar, cr))
        offset += report["overflow_pattern"][i]
    for i, ((a, c), (ar, cr)) in enumerate(zip(coefficients, reversals)):
        expected = coefficients[(i+1) % period]
        if i == period-1:
            expected = (expected[0]*base**growth, expected[1])
        assert (a+ar, c+cr) == expected
        counts["independent_fixed_word_polynomial_identities"] += 1
    for parameter in (1, 2, 8, 18):
        actual = int(coefficients[0][0]*base**parameter+coefficients[0][1])
        for phase, (a, c) in zip(phases, coefficients):
            word = (phase["prefix_digits_most_first"]
                    + [phase["bulk_digit"]]*(parameter+phase["run_length"]["constant"])
                    + phase["suffix_digits_most_first"])
            assert actual == value(word, base) == a*base**parameter+c
            assert actual != reverse(actual, base)
            actual += reverse(actual, base)
            counts["independent_integer_reverse_add_steps"] += 1
        assert actual == coefficients[0][0]*base**(parameter+growth)+coefficients[0][1]
    counts["independently_verified_families"] += 1


def validate_graph(report, cache, counts):
    base, period = report["base"], report["period"]
    overflow = tuple(report["overflow_pattern"])
    digits = tuple(report["bulk_digits"])
    anchors = [i for i in range(period) if overflow[(i-1) % period]]
    initial = (0,)*period+overflow+(1,)*len(anchors)
    e = tuple(2*d // (base-1) for d in digits)
    bulk = e+e+tuple(digits[i] for i in anchors)
    assert initial == tuple(report["initial_state"])
    assert bulk == tuple(report["bulk_target_state"])
    assert overflow[-1] == 1 and all(digits[(i+1) % period] == 2*d % (base-1) for i, d in enumerate(digits))
    nodes = report["nodes"]
    assert [row["id"] for row in nodes] == list(range(len(nodes)))
    assert len({(tuple(row["state"]), row["mismatch_mask"]) for row in nodes}) == len(nodes)

    def check_edges(state, mask, recorded, first=False):
        cache_key = (base, overflow, tuple(state), first)
        if cache_key not in cache:
            cache[cache_key] = direct_edges(base, overflow, state, first)
        actual = set(map(edge_key, recorded))
        assert actual == cache[cache_key]
        assert len(actual) == len(recorded)
        for edge in recorded:
            target = nodes[edge["target_id"]]
            assert tuple(target["state"]) == tuple(edge["target_state"])
            assert target["mismatch_mask"] == mask | edge["mismatch_mask"]
        counts["complete_edge_sets_checked"] += 1
        counts["recorded_edges_checked"] += len(recorded)

    check_edges(initial, 0, report["initial_edges"], True)
    for row in nodes:
        if row["expanded"]:
            check_edges(tuple(row["state"]), row["mismatch_mask"], row["edges"])
    reached = {edge["target_id"] for edge in report["initial_edges"]}
    queue = deque(reached)
    while queue:
        for edge in nodes[queue.popleft()]["edges"]:
            if edge["target_id"] not in reached:
                reached.add(edge["target_id"])
                queue.append(edge["target_id"])
    assert reached == set(range(len(nodes)))
    masks = sorted({row["mismatch_mask"] for row in nodes if tuple(row["state"]) == bulk})
    assert masks == report["reachable_bulk_mismatch_masks"]
    complete_mask = (1 << period)-1
    if report["graph_exhausted"]:
        assert all(row["expanded"] for row in nodes)
        assert complete_mask not in masks
        assert report["status"] == "no_one_run_cycle_for_this_period_and_overflow_pattern"
        counts["complete_negative_graphs_verified"] += 1
    elif report["status"] == "verified_one_run_period_family":
        assert complete_mask in masks
        validate_family(report, counts)
    else:
        raise AssertionError("the default audited artifact must not contain state-limited graphs")
    counts["state_mask_pairs_checked"] += len(nodes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=ROOT / "results/one_run_period_graphs.json")
    parser.add_argument("--output", type=Path, default=ROOT / "results/one_run_period_validation.json")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    counts = {key: 0 for key in ("complete_edge_sets_checked", "recorded_edges_checked",
              "complete_negative_graphs_verified", "state_mask_pairs_checked",
              "independently_verified_families", "independent_fixed_word_polynomial_identities",
              "independent_integer_reverse_add_steps")}
    cache = {}
    for group in data["groups"]:
        expected = set(product((0, 1), repeat=group["period"]))-{(0,)*group["period"]}
        assert {tuple(row["input_overflow_pattern"]) for row in group["patterns"]} == expected
        assert len(group["patterns"]) == len(expected)
        for row in group["patterns"]:
            validate_graph(row, cache, counts)
        assert group["all_patterns_excluded"]
    validate_graph(data["known_base_four_positive_control"]["report"], cache, counts)
    result = {"status": "independent_one_run_period_graph_audit_passed",
              "source": str(args.input.relative_to(ROOT)) if args.input.is_relative_to(ROOT) else str(args.input),
              "source_sha256": sha256(args.input.read_bytes()).hexdigest(),
              "distinct_exhaustive_integer_edge_enumerations": len(cache), **counts,
              "proof_document": "docs/one-run-period-automaton.md",
              "scope": "Complete edge sets and reachability for the saved default graphs; exact word-polynomial and digit checks for the positive control.",
              "period_twelve_profile_audited": False}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
