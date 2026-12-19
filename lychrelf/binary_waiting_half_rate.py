"""Uniform half-rate padding through an exact two-wait image invariant."""

from .binary_backward_padding import intersection_certificate, preimage
from .binary_output_language import CAP, StateLimit, encoded_dfa, minimize, transform
from .binary_variable_returns import actual_gap_pair
from .binary_waiting_loops import normalize_middle


UNIVERSAL = ([(0, 0, 0, 0, 1, 1, 1), (-1,)*7], {1}, 0)
NORMAL = ([(-1, -1, -1, 1, -1, -1, 2), (1, 1, 1, 1, 2, 2, 2), (-1,)*7], {2}, 0)


def intersect(left, right):
    product = intersection_certificate(left, right)
    return minimize(product["successors"], set(product["accepting_indices"])), product


def complement(dfa):
    rows, accept, start = dfa
    sink = len(rows)
    return ([tuple(t if t >= 0 else sink for t in row) for row in rows] + [(sink,)*7],
            set(range(sink+1))-accept, start)


def prefix_padding(dfa):
    rows, accept, start = dfa
    return ([(-1, -1, start+1, -1, -1, -1, -1)]
            + [tuple(t+1 if t >= 0 else -1 for t in row) for row in rows],
            {q+1 for q in accept}, 0)


def inverse_wait(dfa):
    stages = []
    for op, alpha in (("P", 1), ("L", 0)):
        dfa, counts = preimage(dfa, op, alpha)
        stages.append({"operation": op, "alpha": alpha, "counts": counts,
                       "automaton": encoded_dfa(dfa)})
    return dfa, stages


def build_certificate():
    image, forward = UNIVERSAL, []
    for op, alpha in (("L", 0), ("P", 1))*2:
        image, counts = transform(image, op, alpha)
        forward.append({"operation": op, "alpha": alpha, "counts": counts,
                        "automaton": encoded_dfa(image)})
    # K consists of normalized endpoint-one words outside the raw image W^2(all).
    excluded, complement_product = intersect(complement(image), NORMAL)
    one_zero, zero_stages = inverse_wait(NORMAL)
    one_zero, zero_normal_product = intersect(one_zero, NORMAL)
    base = intersection_certificate(one_zero, image)
    assert base["empty"]
    after_zero, first_backward = inverse_wait(excluded)
    padded = prefix_padding(after_zero)
    before_one, second_backward = inverse_wait(padded)
    before_one, pattern_normal_product = intersect(before_one, NORMAL)
    invariant = intersection_certificate(before_one, image)
    assert invariant["empty"]
    return {
        "schema": "binary-waiting-half-rate-v1", "state_cap": CAP,
        "universal": encoded_dfa(UNIVERSAL), "normal": encoded_dfa(NORMAL),
        "forward_image_stages": forward,
        "normalized_complement": encoded_dfa(excluded),
        "complement_intersection": complement_product,
        "zero_step_preimage_stages": zero_stages,
        "zero_step_normalization_intersection": zero_normal_product,
        "normalized_zero_step_sources": encoded_dfa(one_zero),
        "base_empty_intersection": base,
        "backward_zero_stages": first_backward,
        "padded_preimage": encoded_dfa(padded),
        "backward_one_stages": second_backward,
        "pattern_normalization_intersection": pattern_normal_product,
        "normalized_pattern_preimage": encoded_dfa(before_one),
        "invariant_empty_intersection": invariant,
        "universal_half_rate_proved": True,
        "normalized_width_bound_proved": True,
        "every_infinite_wait_eventually_normalized_periodic": True,
        "all_normalized_cycles_have_period_two_asserted": False,
        "ordinary_binary_reverse_add_classified": False,
    }


def classify_waiting_with_proved_bound(value, width):
    """Decide a finite middle's waiting fate by exact normalization.

    There is no empirical step cutoff. The theorem bounds normalized width
    by initial normalized width plus two, so a repeat or exit must occur.
    The worst-case state bound is exponential in the input width.
    """
    value, width, original_padding = normalize_middle(value, width)
    initial_width = width
    maximum_states = 1 << (initial_width+1)
    seen, path, absorptions = {}, [], []
    while (value, width) not in seen:
        assert width <= initial_width+2
        seen[value, width] = len(path)
        path.append([value, width])
        result = actual_gap_pair(value, width)
        if result["kind"] != "loop":
            return {"kind": result["kind"], "completed_loops": len(absorptions),
                    "path": path, "absorptions": absorptions,
                    "initial_padding": original_padding, "normalized_width_bound": initial_width+2,
                    "finite_wait_bound": maximum_states}
        value, width, removed = normalize_middle(result["middle"], result["middle_width"])
        absorptions.append(removed)
        assert len(absorptions) <= maximum_states+1
    start = seen[value, width]
    cycle = path[start:]
    assert len(cycle) == 2*sum(absorptions[start:])
    return {"kind": "infinite_wait", "completed_loops": len(absorptions),
            "path": path, "absorptions": absorptions, "cycle_start": start, "cycle": cycle,
            "initial_padding": original_padding, "normalized_width_bound": initial_width+2,
            "finite_wait_bound": maximum_states}
