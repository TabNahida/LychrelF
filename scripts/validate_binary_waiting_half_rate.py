"""Independent automata and whole-integer audit of the half-rate invariant.

Only frozen independent checker modules are imported. Neither the new
producer nor any package implementation is imported.
"""

from collections import deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_output_language import (
    check_dfa_structure, normalization, preserve, verify_image_stage,
)
from scripts.validate_binary_backward_padding import verify_intersection, verify_inverse_stage

CHECKPOINT = "results/padding_checkpoint_verification.json"
CHECKPOINT_SHA = "17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091"
CERTIFICATE = "results/binary_waiting_half_rate_certificate.json.gz"


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def equivalent(left, right):
    if right["accepting"]:
        check_dfa_structure(right)
    first = left["start"], right["start"]
    seen, queue = {first}, deque([first])
    while queue:
        a, b = queue.popleft()
        assert (a in left["accepting"]) == (b in right["accepting"]), "Derived language mismatch"
        for symbol in range(7):
            x = left["rows"][a][symbol] if a >= 0 else -1
            y = right["rows"][b][symbol] if b >= 0 else -1
            if (x, y) not in seen:
                seen.add((x, y))
                queue.append((x, y))
    return len(seen)


def intersection(left, right, saved, claimed):
    states = [(left["start"], right["start"])]
    ids, rows, accept = {states[0]: 0}, [], []
    for i, (a, b) in enumerate(states):
        if a in left["accepting"] and b in right["accepting"]:
            accept.append(i)
        row = []
        for letter in range(7):
            target = left["rows"][a][letter], right["rows"][b][letter]
            if min(target) < 0:
                row.append(-1)
                continue
            if target not in ids:
                ids[target] = len(states)
                states.append(target)
            row.append(ids[target])
        rows.append(row)
    assert saved == {"complete": True, "states": [list(s) for s in states], "successors": rows,
                     "accepting_indices": accept, "empty": not accept}
    checked = equivalent({"rows": rows, "accepting": accept, "start": 0}, claimed)
    return {"product_states": len(states), "equivalence_states": checked}


def whole_wait(value, width):
    number = (95 << (width+7)) + (value << 7)
    first = number + int(bin(number)[2:][::-1], 2)
    if first & 127 != 125 or first >> (width+7) != 96:
        return "first_carry_failure", None
    second = first + int(bin(first)[2:][::-1], 2)
    assert second & 127 == 0
    exterior = second >> (width+8)
    assert exterior in (95, 96)
    if exterior == 96:
        return "reset", None
    return "loop", ((second >> 7) % (1 << (width+1)), width+1)


def whole_fate(value, width):
    value, width, initial_padding = normalization(value, width)
    initial_width, limit = width, 1 << (width+1)
    history, path, absorbed = {}, [], []
    while (value, width) not in history:
        assert width <= initial_width+2
        history[value, width] = len(path)
        path.append([value, width])
        kind, result = whole_wait(value, width)
        if kind != "loop":
            return {"kind": kind, "completed_loops": len(absorbed), "path": path, "absorptions": absorbed,
                    "initial_padding": initial_padding, "normalized_width_bound": initial_width+2,
                    "finite_wait_bound": limit}
        value, width, padding = normalization(*result)
        absorbed.append(padding)
        assert len(absorbed) <= limit+1
    index = history[value, width]
    cycle = path[index:]
    assert len(cycle) == 2*sum(absorbed[index:])
    return {"kind": "infinite_wait", "completed_loops": len(absorbed), "path": path,
            "absorptions": absorbed, "cycle_start": index, "cycle": cycle,
            "initial_padding": initial_padding, "normalized_width_bound": initial_width+2,
            "finite_wait_bound": limit}


def verify_controls(control):
    assert control["maximum_initial_width"] == control["raw_wait_prefix_limit"] == 12
    paths, fates, successes = [], [], 0
    totals = {key: 0 for key in ("first_carry_failure", "reset", "infinite_wait")}
    for width in range(13):
        for value in range(1 << width):
            _, initial_width, initial_padding = normalization(value, width)
            x, n, trace = value, width, []
            for g in range(1, 13):
                kind, result = whole_wait(x, n)
                if kind != "loop":
                    break
                x, n = result
                _, m, padding = normalization(x, n)
                assert padding >= initial_padding+(g-1)//2
                assert m <= initial_width+2-(g % 2)
                trace.append([x, n, padding, m])
                successes += 1
            paths.append([value, width, initial_padding, trace])
            fate = whole_fate(value, width)
            totals[fate["kind"]] += 1
            fates.append([value, width, fate])
    assert len(paths) == control["inputs"] == 8191
    assert control["path_rows_sha256"] == sha256(json.dumps(paths, separators=(",", ":")).encode()).hexdigest()
    assert control["fate_rows_sha256"] == sha256(json.dumps(fates, separators=(",", ":")).encode()).hexdigest()
    assert control["complete_fate_counts"] == totals == {
        "first_carry_failure": 4159, "reset": 2966, "infinite_wait": 1066}
    assert [row["input"] for row in control["named_fates"]] == [[33, 6], [143, 8], [12448819, 24], [5043233, 23]]
    for row in control["named_fates"]:
        assert row["result"] == whole_fate(*row["input"])
    return {"initial_middles": len(paths), "successful_raw_wait_prefixes": successes,
            "complete_fate_counts": totals, "named_fates": len(control["named_fates"])}


def validate(cert, check_hashes=True, check_finite_controls=True):
    assert cert["schema"] == "binary-waiting-half-rate-v1" and cert["state_cap"] == 100000
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 934
    assert cert["checkpoint"] == CHECKPOINT and cert["checkpoint_sha256"] == CHECKPOINT_SHA
    assert cert["preserved_non_overview_bindings"] == 934
    if check_hashes:
        for path, expected in cert["source_hashes"].items():
            assert digest(path) == expected, path
    for flag in ("universal_half_rate_proved", "normalized_width_bound_proved",
                 "every_infinite_wait_eventually_normalized_periodic"):
        assert cert[flag] is True
    for flag in ("all_normalized_cycles_have_period_two_asserted", "ordinary_binary_reverse_add_classified"):
        assert cert[flag] is False
    universal = {"rows": [[0, 0, 0, 0, 1, 1, 1], [-1]*7], "accepting": [1], "start": 0}
    normal = {"rows": [[-1, -1, -1, 1, -1, -1, 2], [1, 1, 1, 1, 2, 2, 2], [-1]*7],
              "accepting": [2], "start": 0}
    assert cert["universal"] == universal and cert["normal"] == normal
    forward = cert["forward_image_stages"]
    assert [(s["operation"], s["alpha"]) for s in forward] == [("L", 0), ("P", 1)]*2
    image, forward_checks = universal, []
    for stage in forward:
        forward_checks.append(verify_image_stage(image, stage))
        image = stage["automaton"]
    sink = len(image["rows"])
    complement = {"rows": [[x if x >= 0 else sink for x in row] for row in image["rows"]]+[[sink]*7],
                  "accepting": sorted(set(range(sink+1))-set(image["accepting"])), "start": image["start"]}
    excluded = cert["normalized_complement"]
    derived = [intersection(complement, normal, cert["complement_intersection"], excluded)]
    inverse_checks = []

    def check_wait(previous, stages):
        assert [(s["operation"], s["alpha"]) for s in stages] == [("P", 1), ("L", 0)]
        for stage in stages:
            inverse_checks.append(verify_inverse_stage(previous, stage))
            previous = stage["automaton"]
        return previous

    raw_zero = check_wait(normal, cert["zero_step_preimage_stages"])
    zero = cert["normalized_zero_step_sources"]
    derived.append(intersection(raw_zero, normal, cert["zero_step_normalization_intersection"], zero))
    base = verify_intersection(cert["base_empty_intersection"], zero, image)
    before_zero = check_wait(excluded, cert["backward_zero_stages"])
    padded = {"rows": [[-1, -1, before_zero["start"]+1, -1, -1, -1, -1]]
                        + [[t+1 if t >= 0 else -1 for t in row] for row in before_zero["rows"]],
              "accepting": [q+1 for q in before_zero["accepting"]], "start": 0}
    assert cert["padded_preimage"] == padded
    raw_pattern = check_wait(padded, cert["backward_one_stages"])
    pattern = cert["normalized_pattern_preimage"]
    derived.append(intersection(raw_pattern, normal, cert["pattern_normalization_intersection"], pattern))
    invariant = verify_intersection(cert["invariant_empty_intersection"], pattern, image)
    assert (len(image["rows"]), len(excluded["rows"]), len(pattern["rows"])) == (425, 427, 707)
    assert (base["states"], invariant["states"]) == (3, 5)
    result = {"status": "binary_waiting_half_rate_independently_verified",
              "preserved_non_overview_bindings": 934,
              "imports_new_producer_or_package_arithmetic": False,
              "forward_equivalences": forward_checks, "backward_equivalences": inverse_checks,
              "derived_language_equivalences": derived, "base_disjointness": base,
              "invariant_disjointness": invariant,
              "uniform_half_rate_proved": True, "normalized_width_bound_proved": True,
              "every_infinite_wait_eventually_normalized_periodic": True,
              "all_normalized_cycles_have_period_two_asserted": False}
    if check_finite_controls:
        result["finite_controls"] = verify_controls(cert["finite_controls"])
    return result


def main():
    cert = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    result = validate(cert)
    result.update({"checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
                   "certificate": CERTIFICATE, "certificate_sha256": digest(CERTIFICATE),
                   "source_hashes": {**cert["source_hashes"],
                                     "scripts/validate_binary_waiting_half_rate.py": digest("scripts/validate_binary_waiting_half_rate.py")}})
    (ROOT/"results/binary_waiting_half_rate_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key != "source_hashes"}))


if __name__ == "__main__":
    main()
