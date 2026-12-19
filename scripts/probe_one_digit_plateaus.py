"""Generate exact plateau records and finite path certificates for an L2 pump."""

from collections import Counter, deque
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.core_image_language import image_carry_step
from lychrelf.one_digit_plateaus import (
    carry_polynomial_rhs, no_carry_next, plateau_step, pump_pairs,
)
from lychrelf.repeated_core_images import ExactCoreImageLanguage, NextCoreImageLanguage
from probe_repeated_core_images import encode


def transition_witness(language, pair_sum, source, target):
    if source is None:
        return None
    delayed, left, right, old = source
    low, next_left, next_right, following = target
    for high in language.predecessor.high_options(delayed, old):
        if language.predecessor.step(delayed, high, old) != following:
            continue
        z_low = low+high+left-language.base*next_left
        z_high = low+high+next_right-language.base*right
        if 0 <= z_low < language.base and 0 <= z_high < language.base and z_low+z_high == pair_sum:
            return high
    raise AssertionError("a generated raw transition must have a column witness")


def path_certificate(language, pairs, second, initial, final=None, center=None):
    """Backtrack one concrete raw NFA path, avoiding a whole subset graph."""
    layers, seconds, subset = [], [second], set(initial)
    for low, high in pairs:
        step = image_carry_step(language.base, low, high, seconds[-1])
        assert step is not None
        following = step[0]
        pair_sum = low-seconds[-1][0]+language.base*following[0]
        parents = {}
        for source in sorted(subset, key=repr):
            for target in language.raw_next(pair_sum, source):
                parents.setdefault(target, source)
        assert parents
        layers.append(parents)
        seconds.append(following)
        subset = set(parents)
    if final is None:
        final = next(raw for raw in sorted(subset, key=repr)
                     if language.center(center, (*seconds[-1], frozenset({raw}))))
    assert final in subset
    states = [final]
    for parents in reversed(layers):
        states.append(parents[states[-1]])
    states.reverse()
    witnesses = []
    for index, (low, _) in enumerate(pairs):
        pair_sum = low-seconds[index][0]+language.base*seconds[index+1][0]
        witnesses.append(transition_witness(language, pair_sum, states[index], states[index+1]))
    result = {"raw_states": [encode(raw) for raw in states],
              "second_carries": seconds, "input_high_witnesses": witnesses}
    if center is not None:
        delayed, left, right, old = final
        for high in language.predecessor.high_options(delayed, old):
            new = language.predecessor.step(delayed, high, old)
            middle = 2*high+left-language.base*right
            if (new is not None and language.predecessor.center(None, new)
                    and 0 <= middle < language.base
                    and 2*middle+seconds[-1][0]-language.base*seconds[-1][1] == center):
                result["center_input_high"] = high
                break
        else:
            raise AssertionError("accepted center needs a witness")
    return result, states[0]


def certify_pump(base):
    language = NextCoreImageLanguage(ExactCoreImageLanguage(base))
    assert language.complete
    prefix, loop, endings = pump_pairs(base)
    anchor = (1, 1, 0, (1, 1, 4))
    prefix_path, initial = path_certificate(language, prefix, (1, 0),
                                             language.initial[2], final=anchor)
    assert tuple(prefix_path["second_carries"][-1]) == (0, 1)
    loop_path, _ = path_certificate(language, loop, (0, 1), {anchor}, final=anchor)
    assert tuple(loop_path["second_carries"][-1]) == (0, 1)
    queue, visited, padding = deque([(None, 0)]), {None}, None
    while queue:
        raw, depth = queue.popleft()
        if raw == initial:
            padding, _ = path_certificate(language, [(0, base-1)]*depth, (1, 0),
                                           {None}, final=initial)
            break
        for target in language.padding_edges[raw]:
            if target not in visited:
                visited.add(target)
                queue.append((target, depth+1))
    assert padding is not None
    branches = {}
    for name, (pairs, center) in endings.items():
        branches[name], _ = path_certificate(language, pairs, (0, 1), {anchor}, center=center)
    return {"base": base, "anchor": encode(anchor), "padding": padding,
            "prefix": prefix_path, "loop": loop_path, "branches": branches,
            "prefix_pairs": len(prefix), "loop_pairs": len(loop),
            "scope": "A finite prefix, a closed raw NFA loop, and two accepting completions. No assertion of reachability from Q021."}


def trajectory(base, maximum_steps):
    word, previous, formal = [2, 0], [0], [2, 0]
    first_carry = None
    depths, carries, snapshots = Counter(), Counter(), []
    identity_checks = 0
    status = "unresolved_step_limit"
    completed = 0
    for step in range(maximum_steps):
        result = plateau_step(word, base)
        depth_key = str(result.decisive_depth) if result.decisive_depth is not None else "all_critical"
        depths[depth_key] += 1
        carries["first_addition_carry_columns"] += sum(result.first_carries)
        carries["second_addition_carry_columns"] += sum(result.second_carries)
        if first_carry is None:
            formal = no_carry_next(formal, len(formal))
            any_carry = any(result.first_carries) or any(result.second_carries)
            if any_carry:
                first_carry = step+1
                assert max(formal) >= base
            else:
                assert result.continues and formal == list(result.output_digits[1:])
        selected = step < 64 or step % 64 == 0 or step+1 == maximum_steps or not result.continues
        if selected:
            if result.continues:
                assert carry_polynomial_rhs(word, base, previous, result) == list(result.output_digits[1:])
                identity_checks += 1
            snapshots.append({"input_step": step, "input_width": len(word)+1,
                              "continues": result.continues, "decisive_depth": result.decisive_depth,
                              "first_carry_columns": sum(result.first_carries),
                              "second_carry_columns": sum(result.second_carries),
                              "output_low_digits": list(result.output_digits[:12]),
                              "output_high_digits": list(result.output_digits[-12:][::-1])})
        completed += 1
        word, previous = list(result.output_digits[1:]), list(result.second_carries)
        if not result.continues:
            status = "plateau_exit_last_digit_two"
            break
    last = list(result.output_digits)
    return {"base": base, "maximum_steps": maximum_steps, "status": status,
            "maps_completed": completed, "terminal_width": len(last),
            "terminal_digits_most_first": last[::-1], "first_carry_output_step": first_carry,
            "decisive_depth_histogram": dict(sorted(depths.items())),
            "carry_column_counts": dict(carries), "coefficient_identity_checks": identity_checks,
            "snapshots": snapshots}


def main():
    certificates = [certify_pump(base) for base in (14, 1634)]
    certificate_path = ROOT/"results/one_digit_plateau_certificates.json.gz"
    with gzip.open(certificate_path, "wt") as stream:
        json.dump({"encoding": "Lists encode tuple states; path digits are reconstructed from pump_pairs.",
                   "certificates": certificates}, stream, separators=(",", ":"))
    rows = [trajectory(base, cap) for base, cap in
            ((14, 8190), (26, 8190), (170, 8190), (326, 8190),
             (1010, 8190), (1106, 8190), (1634, 8190))]
    path = ROOT/"results/one_digit_plateaus.json.gz"
    result = {"proof_document": "docs/one-digit-plateaus.md", "rows": rows,
              "certificate": str(certificate_path.relative_to(ROOT)),
              "certificate_sha256": hashlib.sha256(certificate_path.read_bytes()).hexdigest(),
              "scope": "Exact finite Q021 prefixes only. Base 1634 retains the previously explored 8190-map cap. Plateau exit is not itself termination. Pump families have two normalized predecessors but are not shown Q021-reachable."}
    with gzip.open(path, "wt") as stream:
        json.dump(result, stream, separators=(",", ":"))
    summary = {key: value for key, value in result.items() if key != "rows"}
    summary["rows"] = [{key: value for key, value in row.items()
                         if key not in ("terminal_digits_most_first", "snapshots")} for row in rows]
    summary["full_records"] = str(path.relative_to(ROOT))
    summary["pump_certificates"] = [{"base": c["base"], "prefix_pairs": c["prefix_pairs"],
                                      "loop_pairs": c["loop_pairs"],
                                      "raw_path_edges": sum(len(c[key]["input_high_witnesses"])
                                                            for key in ("padding", "prefix", "loop"))+2}
                                     for c in certificates]
    (ROOT/"results/one_digit_plateaus.json").write_text(json.dumps(summary, indent=2)+"\n")
    print(json.dumps(summary))


if __name__ == "__main__":
    main()
