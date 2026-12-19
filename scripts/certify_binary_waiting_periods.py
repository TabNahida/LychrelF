"""Freeze the all-width period-six exclusion and cycle-band restrictions."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_periods import build_certificate
from scripts.validate_binary_output_language import preserve

CHECKPOINT = "results/inverse_checkpoint_verification.json"
CHECKPOINT_SHA = "6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c"
OUTPUT = "results/binary_waiting_periods_certificate.json.gz"


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def fixed_width_control(value, width):
    trace = [[value, width]]
    for _ in range(2):
        row = actual_gap_pair(*trace[-1])
        assert row["kind"] == "loop"
        trace.append([row["middle"], row["middle_width"]])
    assert trace[-1][0] % 2 == 0
    output = (trace[-1][0]-(1 << (width+1)))//2
    assert 0 <= output < 1 << width
    return {"input": [value, width], "raw_wait_trace": trace[1:], "T_output": [output, width]}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 968
    report = build_certificate()
    report.update({"checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
                   "preserved_non_overview_bindings": 968,
                   "fixed_width_nonmonotone_controls": [fixed_width_control(x, n)
                                                        for x, n in ((9, 4), (21, 5), (297, 9), (389, 9))]})
    paths = [CHECKPOINT, "docs/binary-waiting-periods.md", "lychrelf/binary_waiting_periods.py",
             "tests/test_binary_waiting_periods.py", "scripts/certify_binary_waiting_periods.py",
             "scripts/long_core_return_automaton.py", "scripts/validate_long_core_returns.py",
             "scripts/validate_binary_output_language.py", "lychrelf/binary_variable_returns.py",
             "docs/binary-waiting-half-rate.md", "docs/binary-waiting-attractor.md",
             "docs/core-period-congruences.md", "docs/long-core-returns.md",
             "results/core_return_automata_bases2_36.json", "results/core_return_automaton_validation.json",
             "results/long_core_return_automata_radius2.json", "results/long_core_return_validation.json",
             "results/binary_waiting_loops_certificate.json", "results/binary_waiting_loops_validation.json"]
    report["source_hashes"] = {path: digest(path) for path in paths}
    payload = json.dumps(report, separators=(",", ":")).encode()
    (ROOT/OUTPUT).write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({"certificate": OUTPUT, "payload_bytes": len(payload),
                      "graph_states": report["long_graph"]["states_discovered"],
                      "graph_edges": report["long_graph"]["edges"],
                      "inclusion": report["inclusion_in_two_core_step_language"]}))


if __name__ == "__main__":
    main()
