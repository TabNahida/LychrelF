"""Audit the four-successor recurrence and every selected search graph.

All search prefixes are rebuilt with the older independent enumeration of
256 carry assignments. No recurrence edge is used to rebuild a graph.
Accepted words additionally satisfy the raw integer equations.
"""

from collections import Counter, deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_return_recurrence import inward_edges
from core_return_automaton import initial_states as old_initial_states
from probe_outer_bases import scalar_criterion
from validate_core_return_automaton import independent_edges, direct_return


def centered(base, state):
    p, t, cl, cr, dl, dr, el, er, hl, hr = state
    y = 2*t + el - base*er
    return cl == cr and dl == dr and 0 <= y < base and 2*y + hl == p + base*hr


def rebuild(row):
    base = row["base"]
    starts = set(old_initial_states(base))
    queue = deque((s, 0) for s in sorted(starts))
    seen = set(starts)
    digest = sha256()
    processed = edge_count = 0
    best_width = None
    maximum_depth = 0
    while queue:
        s, depth = queue.popleft()
        if best_width is not None and 2*depth+1 > best_width:
            break
        maximum_depth = max(maximum_depth, depth)
        if centered(base, s):
            best_width = min(best_width or 2*depth+1, 2*depth+1)
        edges = sorted(independent_edges(base, s))
        assert len(edges) <= 4
        digest.update(json.dumps([s, edges], separators=(",", ":")).encode() + b"\n")
        processed += 1
        edge_count += len(edges)
        for target, _, _, accepted in edges:
            if accepted:
                best_width = min(best_width or 2*depth+2, 2*depth+2)
            if target not in seen:
                seen.add(target)
                queue.append((target, depth+1))
        assert len(seen) <= row["state_cap"], "This validator expects the uncapped completed survey."
    assert row["processed_graph_sha256"] == digest.hexdigest()
    assert row["processed_states"] == processed
    assert row["discovered_states"] == len(seen)
    assert row["processed_edges"] == edge_count
    assert row["maximum_processed_fold_depth"] == maximum_depth
    assert row["complete_reachable_graph"] == (processed == len(seen))
    if best_width is None:
        assert row["status"] == "no_exact_core_return_at_any_width"
        assert row["complete_reachable_graph"]
    else:
        assert row["status"] == "exact_core_return_found"
        core = row["core"]
        assert core["width"] == best_width and row["minimum_core_width_certified"]
        word = core["digits_most_first"]
        w = 0
        for digit in word:
            assert 0 <= digit < base
            w = w*base + digit
        assert len(word) == best_width and str(w) == core["value"]
        assert direct_return(w, base, best_width)
        state = tuple(core["initial_state"])
        assert state in starts
        low, high = [state[0]], []
        for target, left, right, flag in core["folded_path"]:
            edge = (tuple(target), left, right, flag)
            assert edge in independent_edges(base, state)
            low.append(left)
            high.append(right)
            state = edge[0]
        if core["center"] == "even":
            assert flag
            low.pop()
        else:
            assert centered(base, state)
        assert high + low[::-1] == word
    return {"base": base, "states_verified": processed, "edges_verified": edge_count,
            "minimum_core_width": best_width, "complete_graph": processed == len(seen)}


def main():
    path = ROOT / "results/extended_core_return_search.json"
    source = json.loads(path.read_text(encoding="utf-8"))
    assert source["status"] == "completed_with_explicit_per_base_status"
    for relative, expected in source["sources_sha256"].items():
        assert sha256((ROOT / relative).read_bytes()).hexdigest() == expected
    histogram = Counter()
    examples = {}
    bases = list(range(2, 11))
    for base in bases:
        for digits in product(range(base), repeat=2):
            for bits in product((0, 1), repeat=8):
                state = digits+bits
                actual = inward_edges(base, state)
                assert actual == independent_edges(base, state)
                histogram[len(actual)] += 1
                if len(actual) == 4:
                    examples.setdefault("four_successors", {"base": base, "state": state,
                                                           "edges": sorted(actual)})
    rng = random.Random(20261019)
    sampled = 0
    for base in [14, 25, 26, 950, 951, 1010, 1286, 1634, 2**31, 2**63+2, 2**127+6, 2**127+7]:
        digit_pairs = [(rng.randrange(base), rng.randrange(base)) for _ in range(100)]
        digit_pairs += list(product([0, 1, base//2-1, base//2, base-2, base-1], repeat=2))
        for digits in digit_pairs:
            for bits in product((0, 1), repeat=8):
                state = digits + bits
                assert inward_edges(base, state) == independent_edges(base, state)
                sampled += 1
    selected = {row["base"] for row in source["rows"]}
    rejected = set(source["outer_rejected_bases"])
    required = {b for b in range(source["minimum_base"], source["maximum_base"]+1) if b % 12 == 2}
    assert selected.isdisjoint(rejected) and selected | rejected == required
    for base in sorted(required):
        scalar = scalar_criterion(base)
        assert scalar["outer_shell_exists"] == (base in selected)
    rows = [rebuild(row) for row in source["rows"]]
    result = {
        "status": "independent_extended_core_search_validation_passed",
        "sources_sha256": {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest()
                           for p in [path, ROOT / "lychrelf/core_return_recurrence.py", Path(__file__)]},
        "arbitrary_state_exhaustive_bases": bases,
        "arbitrary_states_checked": sum(histogram.values()),
        "arbitrary_state_outdegree_histogram": dict(sorted(histogram.items())),
        "large_base_sampled_and_boundary_states_checked": sampled,
        "sharpness_examples": examples,
        "selected_graph_prefixes_rebuilt_with_256_carry_enumeration": len(rows),
        "states_independently_rebuilt": sum(row["states_verified"] for row in rows),
        "edges_independently_rebuilt": sum(row["edges_verified"] for row in rows),
        "outer_selection_independently_checked_by_scalar_recurrence": len(required),
        "per_base": rows,
        "accepted_bases": [row["base"] for row in rows if row["minimum_core_width"] is not None],
        "scope": "Exact two-map core return with the specified outer shell, in the recorded base range.",
    }
    (ROOT / "results/extended_core_return_validation.json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: item for key, item in result.items() if key not in ("per_base", "sharpness_examples")}))


if __name__ == "__main__":
    main()
