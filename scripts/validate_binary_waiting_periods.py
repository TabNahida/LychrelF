"""Independently verify the complete six-core-step return exclusion.

The frozen independent checker reconstructs carry edges backward and
centers by digit arithmetic. No new producer or package code is imported.
"""

from collections import deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_long_core_returns import scalar_return, validate_row
from scripts.validate_binary_output_language import full_wait, preserve

CHECKPOINT = "results/inverse_checkpoint_verification.json"
CHECKPOINT_SHA = "6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c"
CERTIFICATE = "results/binary_waiting_periods_certificate.json.gz"


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def inclusion(long_row, short_row):
    long = {row["id"]: row for row in long_row["states"]}
    short = {tuple(row["state"]): row for row in short_row["states"]}
    ids = {s: i for i, s in enumerate(sorted(short))}
    starts = [tuple(s) for s in short_row["initial_states"]]
    queue = deque((i, frozenset(s for s in starts if s[0] == long[i]["state"][2][0]))
                  for i in long_row["initial_states"])
    visited = set(queue)
    records, implications, edges, maximum = [], 0, 0, 0
    while queue:
        i, possible = queue.popleft()
        maximum = max(maximum, len(possible))
        if long[i]["odd_center"]:
            assert any(short[s]["odd_center_accepting"] for s in possible)
            implications += 1
        following_rows = []
        for edge in long[i]["edges"]:
            following, accepts_even = set(), False
            for s in possible:
                for candidate in short[s]["edges"]:
                    if candidate["low_w_digit"] != edge["low"] or candidate["high_w_digit"] != edge["high"]:
                        continue
                    following.add(tuple(candidate["target"]))
                    accepts_even |= candidate["even_center_accepting"]
            if edge["even_center"]:
                assert accepts_even
                implications += 1
            target = edge["target"], frozenset(following)
            following_rows.append([edge["low"], edge["high"],
                                   [target[0], sorted(ids[s] for s in target[1])]])
            if target not in visited:
                visited.add(target)
                queue.append(target)
            edges += 1
        records.append([i, sorted(ids[s] for s in possible), following_rows])
    records.sort(key=lambda row: (row[0], row[1]))
    assert len(visited) <= 100000
    return {"complete": True, "product_states": len(visited), "product_edges": edges,
            "accepting_center_implications": implications, "maximum_short_subset": maximum,
            "difference_witnesses": 0,
            "product_rows_sha256": sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()}


def graph_accepts(row, value, width):
    assert width >= 5
    states = {s["id"]: s for s in row["states"]}
    active = {i for i in row["initial_states"] if states[i]["state"][2][0] == value % 2}
    for depth in range(1, width//2+1):
        low, high = (value >> depth) & 1, (value >> (width-depth)) & 1
        matching = [edge for i in active for edge in states[i]["edges"]
                    if edge["low"] == low and edge["high"] == high]
        if width % 2 == 0 and depth == width//2:
            return any(edge["even_center"] for edge in matching)
        active = {edge["target"] for edge in matching}
    return any(states[i]["odd_center"] for i in active)


def validate(cert, check_hashes=True):
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 968
    assert cert["schema"] == "binary-waiting-periods-v1"
    assert cert["checkpoint"] == CHECKPOINT and cert["checkpoint_sha256"] == CHECKPOINT_SHA
    assert cert["preserved_non_overview_bindings"] == 968
    if check_hashes:
        for path, expected in cert["source_hashes"].items():
            assert digest(path) == expected, path
    row = cert["long_graph"]
    assert row["base"] == 2 and row["core_steps"] == 6 and row["shell_growth"] == 3
    assert row["maximum_states_requested"] == 100000 and row["maximum_seconds_requested"] == 30
    assert row["complete_graph"] and row["stop_reason"] is None
    assert row["states_discovered"] == row["states_expanded"] == len(row["states"]) == 56445
    assert row["edges"] == sum(len(s["edges"]) for s in row["states"]) == 62743
    assert row["short_cores_total"] == 31
    assert row["short_cores_checked"] == 8 and row["short_cores_excluded_by_congruence"] == 23
    graph_result = validate_row(row, 3)
    short = next(r for r in json.loads((ROOT/"results/core_return_automata_bases2_36.json").read_text())["rows"] if r["base"] == 2)
    product = inclusion(row, short)
    assert product == cert["inclusion_in_two_core_step_language"]
    counts, total, graph_controls = [], 0, 0
    for width in range(9):
        accepted = [0, 0]
        for value in range(1 << width):
            digits = [(value >> i) & 1 for i in reversed(range(width))]
            first, third = scalar_return(2, 1, digits), scalar_return(2, 3, digits)
            assert first == third
            accepted[0] += first
            accepted[1] += third
            if width >= 5:
                assert graph_accepts(row, value, width) == third, (value, width)
                graph_controls += 1
            total += 1
        counts.append([width, 1 << width, *accepted])
    assert counts == cert["short_core_and_center_controls"] and total == 511
    for width, claimed in cert["cycle_candidate_counts"]:
        assert claimed == (2**(width-2)-(-1)**width)//3
        actual = sum(x % 3 == (1 << width) % 3
                     for x in range((1 << (width-1))+1, 1 << width, 2))
        assert actual == claimed
    assert [n for n, _ in cert["cycle_candidate_counts"]] == list(range(2, 15))
    assert cert["period_bounds_by_minimum_width"] == [
        [m, 2*(2**(m-1)+(-1)**m)//3] for m in range(3, 14)]
    assert [r["input"] for r in cert["fixed_width_nonmonotone_controls"]] == [[9, 4], [21, 5], [297, 9], [389, 9]]
    for control in cert["fixed_width_nonmonotone_controls"]:
        value, width = control["input"]
        first = full_wait(value, width)
        second = full_wait(*first)
        assert control["raw_wait_trace"] == [first, second]
        assert second[0] % 2 == 0 and second[1] == width+2
        output = (second[0]-(1 << (width+1)))//2
        assert control["T_output"] == [output, width]
    assert [r["T_output"] for r in cert["fixed_width_nonmonotone_controls"]] == [[13, 4], [17, 5], [389, 9], [461, 9]]
    for flag in ("primitive_normalized_waiting_period_six_excluded", "every_cycle_width_span_at_most_two",
                 "every_cycle_absorption_is_zero_or_one"):
        assert cert[flag] is True
    assert cert["least_unexcluded_primitive_period"] == 8
    assert cert["all_primitive_periods_greater_than_two_excluded"] is False
    assert cert["new_ordinary_lychrel_family_claimed"] is False
    return {"status": "binary_waiting_period_six_and_cycle_band_independently_verified",
            "preserved_non_overview_bindings": 968, "imports_new_producer_or_package_code": False,
            "complete_graph_reconstruction": graph_result, "all_width_language_inclusion": product,
            "short_inputs_directly_checked": 31, "all_direct_arithmetic_controls": total,
            "finite_center_graph_membership_controls": graph_controls,
            "candidate_count_widths_checked": 13, "fixed_width_counterexamples_checked": 4,
            "primitive_period_six_excluded": True, "least_unexcluded_primitive_period": 8,
            "all_primitive_periods_greater_than_two_excluded": False}


def main():
    cert = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = validate(cert)
    report.update({"checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
                   "certificate": CERTIFICATE, "certificate_sha256": digest(CERTIFICATE),
                   "source_hashes": {**cert["source_hashes"],
                                     "scripts/validate_binary_waiting_periods.py": digest("scripts/validate_binary_waiting_periods.py")}})
    (ROOT/"results/binary_waiting_periods_validation.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({key: value for key, value in report.items() if key != "source_hashes"}))


if __name__ == "__main__":
    main()
