"""Save exact middle compatibility and actual finite-return counterexamples."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_buffer_return import return_walk
from lychrelf.binary_return_compatibility import realize_walk, reset_walk, trajectory_control
from lychrelf.binary_zero_buffer import reverse_width


def middle_search(walk, widths, *, first_witness_only=False):
    width = walk["width"]
    b = 1 << width
    controls = []
    for row in walk["raw_steps"]:
        x, y = row["source"]
        alpha = (x+reverse_width(y, width))//b
        top = y+reverse_width(x, width)+row["carry"]
        delta = row["overflow"]
        controls.append((alpha, row["carry"], top % 2 if delta else 0, delta))
    records = []
    for middle_width in widths:
        accepted, failures = [], Counter()
        for initial in range(1 << middle_width):
            value, length = initial, middle_width
            for index, (alpha, carry, inserted, delta) in enumerate(controls):
                total = value+reverse_width(value, length)+alpha
                actual_carry, remainder = divmod(total, 1 << length)
                if actual_carry != carry:
                    failures[index] += 1
                    break
                value, length = inserted*(1 << length)+remainder, length+delta
            else:
                accepted.append(initial)
                if first_witness_only:
                    break
        records.append({"middle_width": middle_width, "candidates_checked": initial+1,
                        "complete": initial+1 == 1 << middle_width,
                        "accepted_count": len(accepted), "first_accepted": accepted[:8],
                        "first_failure_step_counts": {str(k): v for k, v in sorted(failures.items())}})
        if accepted and first_witness_only:
            break
    return records


def build_payload():
    walk = return_walk(7)
    first = realize_walk(walk, 1260, 14)
    second = realize_walk(walk, first["final_middle"], first["final_middle_width"])
    reset_controls = []
    for width in (3, 7, 8, 19, 40, 128):
        for middle, middle_width in ((3, 2), (15, 4)):
            reset_controls.append({"width": width, "middle": middle, "middle_width": middle_width,
                                   "realization": realize_walk(reset_walk(width), middle, middle_width)})
    wider = return_walk(8)
    short_history = []
    for previous_pairs, middle, length in ((1, 11, 5), (2, 317, 11)):
        suffix = {"width": 8, "raw_steps": wider["raw_steps"][-(4+2*previous_pairs):-2]}
        short_history.append({"previous_shadow_pairs": previous_pairs, "middle": middle,
                              "middle_width": length, "realization": realize_walk(suffix, middle, length)})
    return {"schema": 1, "scope": "Exact finite-middle equivalence and actual finite counterexamples; no coherent infinite recurrence or Lychrel existence.",
            "isolated_reset_controls": reset_controls, "whole_return": first,
            "short_history_counterexamples": short_history,
            "same_walk_second_application": second,
            "minimum_middle_search_width_seven": middle_search(walk, range(15), first_witness_only=True),
            "trajectory": trajectory_control(),
            "preliminary_bounded_search": {
                "purpose": "Test whether the prescribed all-width return walks have short finite middles",
                "walk_widths": [8, 9, 10, 11, 12],
                "middle_widths_for_all_five": list(range(13, 21)),
                "additional_middle_widths_for_8_9_10": list(range(13)),
                "accepted": 0, "candidate_order": "ascending middle value at each width",
                "time_cap_seconds": 40, "time_cap_reached": False,
                "scope": "Historical bounded discovery only; these negative controls are not used for an impossibility claim and are not replayed by the theorem validator."}}


def main():
    payload = build_payload()
    files = ["lychrelf/binary_return_compatibility.py", "scripts/certify_binary_return_compatibility.py",
             "scripts/validate_binary_return_compatibility.py", "tests/test_binary_return_compatibility.py",
             "docs/binary-return-compatibility.md", "lychrelf/binary_buffer_return.py",
             "lychrelf/binary_zero_buffer.py", "lychrelf/exterior_block_lift.py",
             "results/binary_buffer_return_certificate.json", "docs/binary-buffer-return.md"]
    payload["source_sha256"] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in files}
    path = ROOT/"results/binary_return_compatibility_certificate.json"
    path.write_text(json.dumps(payload, indent=2)+"\n")
    print(json.dumps({"output": str(path), "seed": payload["whole_return"]["initial"],
                      "first_return_compatible": payload["whole_return"]["compatible"],
                      "second_application_compatible": payload["same_walk_second_application"]["compatible"],
                      "normalized_segments": len(payload["trajectory"]["initial_normalized_segments"])}))


if __name__ == "__main__":
    main()
