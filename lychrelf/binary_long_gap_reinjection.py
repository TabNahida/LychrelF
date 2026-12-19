"""P1-image invariance, stronger recovery guards, and forced reinjection."""
import gzip
import json
from pathlib import Path

from .binary_backward_padding import direct_wait_recovery, intersection_certificate, preimage
from .binary_completed_returns import FIXED_CARRIES, PREFIX, completed_return, prefix_transfer
from .binary_output_language import accepts, encoded_dfa, transform
from .binary_reinjection_structure import zero_padding
from .binary_waiting_half_rate import UNIVERSAL, complement
from .binary_zero_buffer import reverse_width

ROOT = Path(__file__).resolve().parents[1]
E_NORMAL = ([(-1, -1, 0, 1, -1, -1, 2), (1, 1, 1, 1, 2, 2, 2), (-1,)*7], {2}, 0)
INVERSES = (("F", 0), ("Z", 0), ("R", 1), ("L", 0)) + (("P", 1), ("L", 0))*3 + (("P", 1),)


def unsafe_four_guards():
    return ([(1, 4, 4, 4, 5, 5, 5), (2, 4, 4, 4, 5, 5, 5),
             (3, 4, 4, 4, 5, 5, 5), (-1, 4, 4, 4, 5, 5, 5),
             (4, 4, 4, 4, 5, 5, 5), (-1,)*7], {5}, 0)


def guard_bound(gap):
    """Bound for a P1-image waiting source; excludes gaps below three."""
    if type(gap) is not int or gap < 3:
        raise ValueError("the strengthened bound requires at least three waits")
    return max(4, gap//2+2)


def ten_guard_prefix():
    radius, states, stages = 10, [(0, 0)], []
    modulus = 1 << radius
    for phase, (operation, alpha) in enumerate(PREFIX):
        transitions, following, carries = [], set(), set()
        for index, (low, high) in enumerate(states):
            next_low = (low + reverse_width(high, radius) + alpha) % modulus
            for central in (0, 1):
                total = high + reverse_width(low, radius) + central
                carry = total // modulus
                assert carry == FIXED_CARRIES[phase]
                assert operation not in ("L", "Z", "P") or carry == int(operation == "L")
                next_high = (total//2 if operation == "F" else total if operation == "Z"
                             else total-modulus if operation == "L" else modulus//2+total//2)
                target = next_low, next_high
                following.add(target)
                carries.add(carry)
                transitions.append((index, central, target, carry))
        targets = sorted(following)
        target_index = {state: i for i, state in enumerate(targets)}
        stages.append({"phase": phase, "operation": operation, "alpha": alpha,
                       "states": states, "high_carries": sorted(carries), "following_states": targets,
                       "transitions": [[source, central, target_index[target], carry]
                                       for source, central, target, carry in transitions]})
        states = targets
    return {"radius": radius, "initial_states": [(0, 0)], "stages": stages,
            "every_central_carry_choice_accepted": True, "carry_word": list(FIXED_CARRIES)}


def build_certificate():
    p_image, image_counts = transform(UNIVERSAL, "P", 1)
    assert len(p_image[0]) == 7 and p_image[0][p_image[2]][2] == p_image[2]
    endpoint_product = intersection_certificate(p_image, complement(E_NORMAL))
    assert endpoint_product["empty"]
    nonoverflow, counts_z = preimage(UNIVERSAL, "Z", 0)
    failure_product = intersection_certificate(p_image, nonoverflow)
    assert failure_product["empty"]
    current, backward = unsafe_four_guards(), []
    for phase, (operation, alpha) in enumerate(INVERSES):
        current, counts = preimage(current, operation, alpha)
        backward.append({"phase": phase, "operation": operation, "alpha": alpha,
                         "counts": counts, "automaton": encoded_dfa(current)})
    assert [row["counts"]["reduced"] for row in backward] == [6, 8, 14, 32, 51, 127, 165, 375, 617, 1029, 1]
    assert not current[1]
    controls = []
    for value, width, gap in ((20031, 15, 3), (2563, 12, 3), (1025, 11, 4)):
        result = direct_wait_recovery(value, width, gap)
        assert result is not None
        controls.append({"input": [value, width], "gap": gap, "result": result,
                         "P1_image": accepts(p_image, value, width),
                         "output_zero_guards": zero_padding(*result["output"])})
    frozen = json.loads(gzip.decompress((ROOT / "results/binary_recovery_image_certificate.json.gz").read_bytes()))
    image = frozen["stages"][-1]["automaton"]
    image = image["rows"], set(image["accepting"]), image["start"]
    sharpness = []
    for value, width in ((512, 21), (32256, 25)):
        prefix = prefix_transfer(value, width)
        sharpness.append({"input": [value, width], "zero_guards": zero_padding(value, width),
                          "recovery_image_member": accepts(image, value, width),
                          "failure_phase": prefix["failure_index"],
                          "carries": [row["carry"] for row in prefix["trace"]]})
    long_input = [28047310848, 56]
    result = completed_return(*long_input)
    assert result["status"] == "completed" and result["loops"] == 16
    output = [result["final_middle"], result["final_width"]]
    following = prefix_transfer(*output)
    assert following["status"] == "prefix_complete"
    return {"schema": "binary-long-gap-reinjection-v1", "state_cap": 100000,
            "universal": encoded_dfa(UNIVERSAL), "E_normal_language": encoded_dfa(E_NORMAL),
            "P1_image_stage": {"operation": "P", "alpha": 1,
                "counts": image_counts, "automaton": encoded_dfa(p_image)},
            "endpoint_empty_product": endpoint_product,
            "nonoverflow_domain_stage": {"operation": "Z", "alpha": 0,
                "counts": counts_z, "automaton": encoded_dfa(nonoverflow)},
            "first_carry_failure_empty_product": failure_product,
            "unsafe_four_guard_language": encoded_dfa(unsafe_four_guards()),
            "backward_stages": backward, "ten_guard_prefix": ten_guard_prefix(),
            "waiting_recovery_controls": controls, "nine_guard_sharpness": sharpness,
            "long_gap_control": {"input": long_input, "gap": 16, "output": output,
                "output_zero_guards": zero_padding(*output), "nonpalindromic": result["nonpalindromic"],
                "next_prefix_status": following["status"],
                "next_prefix_carries": [row["carry"] for row in following["trace"]]},
            "guard_bound_for_g_at_least_3": "p(initial waiting middle) + max(4, floor(g/2)+2)",
            "small_gap_guard_bound": {"gaps": [0, 1, 2], "guards": 3, "uses_frozen_full_prefix_theorem": True},
            "zero_stripped_output_width_increment_bound": 13,
            "next_prefix_guaranteed_from_wait_count": 16,
            "first_carry_failure_after_successful_prefix_excluded": True,
            "arbitrary_completed_return_exclusion_asserted": False,
            "infinite_completed_return_orbit_asserted": False,
            "palindrome_avoidance_assumed": False}
