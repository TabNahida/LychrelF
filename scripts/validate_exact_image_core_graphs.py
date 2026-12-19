"""Independent forward-carry audit of the exact-image radius-five graphs."""

from collections import Counter, deque
from functools import lru_cache
import gzip
from hashlib import sha256
import itertools
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/"scripts"))
from exact_image_filtered_core_returns import initial_state, transitions, odd_center, even_center
from lychrelf.core_exact_image import core_preimage_count
from long_core_return_automaton import initial_states, finish_middle, even_center as raw_even
from validate_core_exact_image import direct_core, literal_options
from validate_core_image_language import literal_pair_options
from validate_endpoint_pruned_graphs import (
    freeze, independent_front_filter, independent_arithmetic_continuation,
    scalar_phase_selected,
)


@lru_cache(maxsize=None)
def literal_mask(base, pair_sum, mask):
    result = 0
    for state in range(4):
        if mask >> state & 1:
            for target, _, _, _ in literal_options(base, pair_sum, state):
                result |= 1 << target
    return result


def literal_center(base, digit, second, mask):
    left, right = second
    if digit is None:
        return left == right and bool(mask & 9)
    for z in range(base):
        if 2*z+left-base*right != digit:
            continue
        t = base-1-z
        for state in range(4):
            if mask >> state & 1:
                a, c = divmod(state, 2)
                if any(2*x+a-base*c == t for x in range(base)):
                    return True
    return False


def literal_odd(base, radius, source):
    mask, (left, right, wrapped) = source
    return (literal_center(base, wrapped[2][2][-1], (left, right), mask)
            and finish_middle(base, radius, wrapped[2]))


def literal_even(base, radius, source, edge):
    (mask, (left, right, wrapped)), low, high = edge
    return (literal_center(base, None, (left, right), mask)
            and raw_even(base, radius, source[1][2][2], (wrapped[2], low, high)))


def forward_edges(base, radius, source):
    """Forward column enumeration; no backward arithmetic tables are used."""
    mask, (left, right, wrapped) = source
    _, _, state = wrapped
    depth, old_highs, low_queue, high_queue, old_carries = state
    layers = 2*radius
    desired_low = 0 if depth < radius else low_queue[0]
    paired_low = low_queue[-1]

    for high_input in range(base):
        h_pairs = literal_pair_options(base, paired_low, high_input, left, right)
        for next_left, next_right in h_pairs:
            pair_sum = paired_low-left+base*next_left
            next_mask = literal_mask(base, pair_sum, mask)
            if not next_mask:
                continue
            desired_high = base-1 if depth < radius else high_queue[0] if radius > 1 else high_input
            for low_input in range(base):
                pending = [(0, low_input, (), ())]
                while pending:
                    layer, incoming, highs, carries = pending.pop()
                    c_l, c_r, d_l, d_r = old_carries[4*layer:4*layer+4]
                    total = incoming+(high_input if layer == 0 else old_highs[layer-1])
                    new_c_l, z_l = divmod(total+c_l, base)
                    for new_c_r in (0, 1):
                        z_r = total+new_c_r-base*c_r
                        if not 0 <= z_r < base:
                            continue
                        new_d_l, next_low = divmod(z_l+z_r+d_l, base)
                        for new_d_r in (0, 1):
                            next_high = z_l+z_r+new_d_r-base*d_r
                            if not 0 <= next_high < base:
                                continue
                            new_carries = carries+(new_c_l, new_c_r, new_d_l, new_d_r)
                            if layer+1 != layers:
                                pending.append((layer+1, next_low, highs+(next_high,), new_carries))
                                continue
                            if next_low != desired_low or next_high != desired_high:
                                continue
                            new_lows = (low_queue+(low_input,))[-radius:]
                            new_highs = (high_queue+(high_input,))[-(radius-1):] if radius > 1 else ()
                            raw_target = (min(radius, depth+1), highs, new_lows, new_highs, new_carries)
                            filtered = independent_front_filter(base, radius, wrapped,
                                                                (raw_target, low_input, high_input))
                            if filtered is not None:
                                endpoint_target, _, _ = filtered
                                yield ((next_mask, (next_left, next_right, endpoint_target)), low_input, high_input)


def h_words(base, width, first_low):
    """Generate H words from raw pair sums and carry bits, independently."""
    def visit(depth, carries, value):
        remaining = width-2*depth
        a, c = carries
        if remaining == 0:
            if a == c:
                yield value
            return
        if remaining == 1:
            for z in range(base):
                digit = 2*z+a-base*c
                if 0 <= digit < base and (depth or digit == first_low):
                    yield value+digit*base**depth
            return
        for raw in range(2*base-1):
            for aa, cc in itertools.product((0, 1), repeat=2):
                low, high = raw+a-base*aa, raw+cc-base*c
                if not (0 <= low < base and 0 <= high < base):
                    continue
                if depth == 0 and low != first_low:
                    continue
                yield from visit(depth+1, (aa, cc),
                                 value+low*base**depth+high*base**(width-1-depth))
    yield from visit(0, (1, 0), 0)


def independent_return(value, base, width, radius):
    original, original_width = value, width
    for _ in range(2*radius):
        value = direct_core(value, base, width)
        if value is None:
            return False
        width += 1
    target = (base**radius-1)*base**(original_width+radius)+original*base**radius
    return value == target


def audit_short(row, previous_rows, previous_hash):
    base, radius = row["base"], row["radius"]
    short = row["short_widths"]
    assert short["complete_exclusion"]
    assert short["previous_dependency"]["audited_source_sha256"] == previous_hash
    checked = scalar = 0
    for entry in short["rows"]:
        width = entry["width"]
        if entry["status"] == "previous_arbitrary_period_exclusion":
            assert previous_rows[base, width]["status"] == "all_candidates_terminate"
            continue
        assert entry["status"] == "complete_phase_selected_exclusion"
        count = tested = 0
        for value in h_words(base, width, (base+1)//2):
            padded, padded_width = value, width
            for _ in range(3 if base % 2 == 0 else 1):
                padded = (base-1)*base**(padded_width+1)+base*padded
                padded_width += 2
            if not core_preimage_count(padded, base, padded_width):
                continue
            count += 1
            if (((16**radius-1)//3*(3*value-1)) % (base-1)
                    or (value-(-1)**width) % (base+1)):
                continue
            tested += 1
            assert not independent_return(value, base, width, radius)
        assert count == entry["image_candidates"] and tested == entry["scalar_candidates"]
        checked += count
        scalar += tested
    assert [entry["width"] for entry in short["rows"]] == list(range(2*radius-1))
    return {"independent_short_image_candidates": checked, "independent_short_scalar_checks": scalar}


def audit_graphs():
    source = ROOT/"results/exact_image_filtered_radius5_graphs.json.gz"
    data = json.load(gzip.open(source, "rt", encoding="utf-8"))
    previous = json.loads((ROOT/"results/normalized_core_termination_validation.json").read_text())
    prior_source = ROOT/previous["source"]
    digest = sha256(prior_source.read_bytes()).hexdigest()
    assert digest == previous["source_sha256"]
    assert previous["status"] == "independent_normalized_core_termination_audit_passed"
    prior_data = json.load(gzip.open(prior_source, "rt", encoding="utf-8"))
    previous_rows = {(row["base"], row["initial_width"]): row for row in prior_data["rows"]}
    summaries = []
    for row in data["rows"]:
        base, radius = row["base"], row["radius"]
        assert row["status"] == "no_return_at_any_core_width" and row["complete_graph"]
        assert not row["witnesses"]
        states = [freeze(record["state"]) for record in row["states"]]
        assert states[0] == initial_state(base, radius)
        assert states[0][1][2][2] in set(initial_states(base, radius))
        checked = discarded = 0
        for index, record in enumerate(row["states"]):
            state = states[index]
            assert record["expanded"] and not literal_odd(base, radius, state)
            assert odd_center(base, radius, state) == literal_odd(base, radius, state)
            expected = set(forward_edges(base, radius, state))
            assert set(transitions(base, radius, state)) == expected
            saved = {(states[e["target"]], e["low"], e["high"]) for e in record["edges"]}
            assert saved <= expected
            for edge in expected:
                assert not literal_even(base, radius, state, edge)
                assert even_center(base, radius, state, edge) == literal_even(base, radius, state, edge)
                if edge not in saved:
                    assert not literal_odd(base, radius, edge[0])
                    assert not independent_arithmetic_continuation(base, radius, edge[0][1][2])
                    discarded += 1
                checked += 1
        reachable, pending = {0}, deque([0])
        while pending:
            for edge in row["states"][pending.popleft()]["edges"]:
                if edge["target"] not in reachable:
                    reachable.add(edge["target"])
                    pending.append(edge["target"])
        assert len(reachable) == len(states)
        assert discarded == row["discarded_certified_dead_edges"]
        summary = {"base": base, "radius": radius, "complete_transition_sets": len(states),
                   "all_filtered_edges_audited": checked, "independent_dead_edge_certificates": discarded,
                   **audit_short(row, previous_rows, digest)}
        summaries.append(summary)
        print(json.dumps(summary), flush=True)
    return summaries, sha256(source.read_bytes()).hexdigest()


def positive_controls():
    comparisons = words = positives = 0
    for base, max_radius, max_width in ((2, 4, 8), (3, 2, 5), (4, 2, 5)):
        for radius in range(1, max_radius+1):
            counts = Counter({initial_state(base, radius): 1})
            for depth in range((max_width+1)//2):
                outgoing = {state: list(transitions(base, radius, state)) for state in counts}
                for even in (False, True):
                    width = 2*depth+1+int(even)
                    if width < 2*radius-1 or width > max_width:
                        continue
                    actual = (sum(n*sum(even_center(base, radius, state, edge) for edge in outgoing[state])
                                  for state, n in counts.items()) if even else
                              sum(n for state, n in counts.items() if odd_center(base, radius, state)))
                    expected = sum(scalar_phase_selected(base, radius, word)
                                   for word in itertools.product(range(base), repeat=width))
                    assert actual == expected
                    comparisons += 1
                    words += base**width
                    positives += expected
                following = Counter()
                for state, count in counts.items():
                    for edge in outgoing[state]:
                        following[edge[0]] += count
                counts = following
    return {"accepted_count_comparisons": comparisons, "direct_words_checked": words,
            "positive_accepted_words_preserved": positives}


def main():
    graphs, digest = audit_graphs()
    result = {"status": "exact_image_radius_five_graph_audit_passed", "source_sha256": digest,
              "proof_document": "docs/core-exact-image-language.md", "complete_negative_graphs": graphs,
              "positive_controls": positive_controls(),
              "scope": "All-width fixed-radius exclusions with independently regenerated forward edges, dead-end certificates, center checks, and complete phase-selected short widths. No all-period exclusion."}
    (ROOT/"results/exact_image_radius5_validation.json").write_text(
        json.dumps(result, indent=2)+"\n", encoding="utf-8")
    print(json.dumps({"status": result["status"], "positive_controls": result["positive_controls"]}), flush=True)


if __name__ == "__main__":
    main()
