"""All-width exclusion of primitive binary waiting period six.

The half-rate theorem also restricts every cycle to a three-width band.
Longer primitive periods are not classified here.
"""

from collections import deque
from hashlib import sha256
import json
from pathlib import Path

from scripts.long_core_return_automaton import analyze, scalar_return

ROOT = Path(__file__).resolve().parents[1]
STATE_CAP = 100000
SECONDS_CAP = 30


def candidate_count(width):
    """Endpoint-one words satisfying the necessary cycle checksum."""
    if type(width) is not int or width < 2:
        raise ValueError("candidate widths must be integers at least two")
    return (2**(width-2)-(-1)**width)//3


def period_bound(minimum_width):
    """Bound a primitive cycle by its distinct middle-level states."""
    if type(minimum_width) is not int or minimum_width < 3:
        raise ValueError("a cycle minimum width is at least three")
    return 2*candidate_count(minimum_width+1)


def inclusion_product(long_row, short_row):
    """Check every long-graph path against all matching short carry paths."""
    long = {row["id"]: row for row in long_row["states"]}
    short_states = sorted(tuple(row["state"]) for row in short_row["states"])
    short_ids = {state: i for i, state in enumerate(short_states)}
    short = {short_ids[tuple(row["state"])]: row for row in short_row["states"]}
    initial = [short_ids[tuple(s)] for s in short_row["initial_states"]]
    queue, seen = deque(), set()
    for source in long_row["initial_states"]:
        low = long[source]["state"][2][0]
        root = source, tuple(i for i in initial if short[i]["state"][0] == low)
        if root not in seen:
            seen.add(root)
            queue.append(root)
    checks, transitions, maximum_subset = 0, 0, 0
    records = []
    while queue:
        source, subset = queue.popleft()
        maximum_subset = max(maximum_subset, len(subset))
        if long[source]["odd_center"]:
            assert any(short[i]["odd_center_accepting"] for i in subset)
            checks += 1
        successors = []
        for edge in long[source]["edges"]:
            matches = [e for i in subset for e in short[i]["edges"]
                       if (e["low_w_digit"], e["high_w_digit"]) == (edge["low"], edge["high"])]
            if edge["even_center"]:
                assert any(e["even_center_accepting"] for e in matches)
                checks += 1
            following = edge["target"], tuple(sorted({short_ids[tuple(e["target"])] for e in matches}))
            successors.append([edge["low"], edge["high"], following])
            if following not in seen:
                if len(seen) >= STATE_CAP:
                    raise RuntimeError("the unchanged inclusion-product state cap was reached")
                seen.add(following)
                queue.append(following)
            transitions += 1
        records.append([source, subset, successors])
    records.sort(key=lambda row: (row[0], row[1]))
    return {"complete": True, "product_states": len(seen), "product_edges": transitions,
            "accepting_center_implications": checks, "maximum_short_subset": maximum_subset,
            "difference_witnesses": 0,
            "product_rows_sha256": sha256(json.dumps(records, separators=(",", ":")).encode()).hexdigest()}


def build_certificate():
    row = analyze(2, 3, max_states=STATE_CAP, max_seconds=SECONDS_CAP)
    assert row["complete_graph"] and row["stop_reason"] is None
    old = json.loads((ROOT/"results/core_return_automata_bases2_36.json").read_text())
    short = next(item for item in old["rows"] if item["base"] == 2)
    containment = inclusion_product(row, short)
    controls = []
    for width in range(9):
        first = third = 0
        for value in range(1 << width):
            digits = [(value >> i) & 1 for i in reversed(range(width))]
            a, b = scalar_return(2, 1, digits), scalar_return(2, 3, digits)
            assert bool(a) == bool(b)
            first += bool(a)
            third += bool(b)
        controls.append([width, 1 << width, first, third])
    return {"schema": "binary-waiting-periods-v1", "long_graph": row,
            "inclusion_in_two_core_step_language": containment,
            "short_core_and_center_controls": controls,
            "cycle_candidate_counts": [[n, candidate_count(n)] for n in range(2, 15)],
            "period_bounds_by_minimum_width": [[m, period_bound(m)] for m in range(3, 14)],
            "primitive_normalized_waiting_period_six_excluded": True,
            "every_cycle_width_span_at_most_two": True,
            "every_cycle_absorption_is_zero_or_one": True,
            "least_unexcluded_primitive_period": 8,
            "all_primitive_periods_greater_than_two_excluded": False,
            "new_ordinary_lychrel_family_claimed": False}
