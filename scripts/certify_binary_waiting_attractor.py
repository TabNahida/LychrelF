"""Freeze the complete two-cycle waiting target and branching subfamily."""

from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_output_language import accepts
from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_attractor import PAIR_LOOPS, branching_middle, two_cycle_language
from lychrelf.binary_waiting_loops import pad_middle

CHECKPOINT = "results/language_checkpoint_verification.json"
CHECKPOINT_SHA = "3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444"
OUTPUT = "results/binary_waiting_attractor_certificate.json"


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def preserve(record):
    count = 0
    for key, item in record.items():
        if key == "overview_documents_sha256":
            continue
        if key.endswith("sha256") and isinstance(item, dict):
            for path, expected in item.items():
                assert digest(path) == expected, path
                count += 1
        elif key.endswith("_sha256") and isinstance(item, str) and isinstance(record.get(key[:-7]), str):
            assert digest(record[key[:-7]]) == item, record[key[:-7]]
            count += 1
        elif isinstance(item, dict):
            count += preserve(item)
    return count


def return_control(value, width):
    first = actual_gap_pair(value, width)
    assert first["kind"] == "loop"
    second = actual_gap_pair(first["middle"], first["middle_width"])
    assert second["kind"] == "loop"
    assert (second["middle"], second["middle_width"]) == pad_middle(value, width)
    return {"input": [value, width],
            "first": [first["middle"], first["middle_width"]],
            "second": [second["middle"], second["middle_width"]]}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 901
    language = two_cycle_language()
    data = language["dfa"]
    dfa = data["rows"], set(data["accepting"]), data["start"]
    q = dfa[0][dfa[2]][3]
    loops = []
    for letters in PAIR_LOOPS:
        state, path = q, [q]
        for letter in letters:
            state = dfa[0][state][letter]
            assert state >= 0
            path.append(state)
        assert state == q and dfa[0][q][5] in dfa[1]
        loops.append({"letters": letters, "state_path": path})
    old = json.loads((ROOT/"results/binary_waiting_loops_certificate.json").read_text())
    cycles = old["classification"]["cycles"] + [[[12448819, 24], [5043233, 23]]]
    cycle_controls = []
    for cycle in cycles:
        for value, width in cycle:
            assert accepts(dfa, value, width)
            cycle_controls.append(return_control(value, width))
    family = []
    choices = [bits for count in range(8) for bits in product((0, 1), repeat=count)]
    for count in (16, 32, 64):
        choices.extend(((0,)*count, (1,)*count, tuple(i % 2 for i in range(count))))
    for bits in choices:
        value, width = branching_middle(bits)
        assert accepts(dfa, value, width)
        family.append({"choices": bits, **return_control(value, width)})
    counts = []
    for width in range(33):
        mass = {dfa[2]: 1}
        for _ in range(width//2):
            nxt = {}
            for state, count in mass.items():
                for target in dfa[0][state][:4]:
                    if target >= 0:
                        nxt[target] = nxt.get(target, 0) + count
            mass = nxt
        total = sum(count for state, count in mass.items()
                    for a in ((5, 6) if width % 2 else (4,)) if dfa[0][state][a] in dfa[1])
        counts.append([width, total])
    sources = [CHECKPOINT, "lychrelf/binary_waiting_attractor.py",
               "lychrelf/core_return_recurrence.py", "lychrelf/binary_output_language.py",
               "lychrelf/binary_waiting_loops.py", "lychrelf/binary_variable_returns.py",
               "docs/binary-waiting-attractor.md", "scripts/certify_binary_waiting_attractor.py",
               "tests/test_binary_waiting_attractor.py", "results/binary_waiting_loops_certificate.json"]
    report = {"status": "complete_normalized_binary_waiting_two_cycle_language",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "preserved_non_overview_bindings": 901, **language,
              "branching_loops": loops, "branching_state": q,
              "known_cycle_controls": cycle_controls, "branching_controls": family,
              "normalized_member_counts_by_width": counts,
              "language_complete_at_every_finite_width": True,
              "all_infinite_waits_classified": False,
              "all_normalized_periods_classified": False,
              "repaired_four_phase_closure_proved": False,
              "new_ordinary_lychrel_family_claimed": False,
              "sources_sha256": {path: digest(path) for path in sources}}
    (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "counts": language["counts"],
                      "known_cycle_members": len(cycle_controls), "branching_controls": len(family)}))


if __name__ == "__main__":
    main()
