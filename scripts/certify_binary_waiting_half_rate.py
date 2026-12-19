"""Certify uniform half-rate padding and bounded normalized waiting width."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_waiting_half_rate import build_certificate, classify_waiting_with_proved_bound
from lychrelf.binary_variable_returns import actual_gap_pair
from lychrelf.binary_waiting_loops import normalize_middle
from scripts.validate_binary_output_language import preserve

CHECKPOINT = "results/padding_checkpoint_verification.json"
CHECKPOINT_SHA = "17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091"
OUTPUT = "results/binary_waiting_half_rate_certificate.json.gz"


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def finite_controls():
    paths, fates = [], []
    totals = {key: 0 for key in ("first_carry_failure", "reset", "infinite_wait")}
    for width in range(13):
        for value in range(1 << width):
            _, initial_width, initial_padding = normalize_middle(value, width)
            x, n, trace = value, width, []
            for g in range(1, 13):
                result = actual_gap_pair(x, n)
                if result["kind"] != "loop":
                    break
                x, n = result["middle"], result["middle_width"]
                _, m, padding = normalize_middle(x, n)
                assert padding >= initial_padding+(g-1)//2
                assert m <= initial_width+2-(g % 2)
                trace.append([x, n, padding, m])
            paths.append([value, width, initial_padding, trace])
            fate = classify_waiting_with_proved_bound(value, width)
            totals[fate["kind"]] += 1
            fates.append([value, width, fate])
    return {"maximum_initial_width": 12, "inputs": len(paths), "raw_wait_prefix_limit": 12,
            "path_rows_sha256": sha256(json.dumps(paths, separators=(",", ":")).encode()).hexdigest(),
            "fate_rows_sha256": sha256(json.dumps(fates, separators=(",", ":")).encode()).hexdigest(),
            "complete_fate_counts": totals,
            "named_fates": [{"input": [x, n], "result": classify_waiting_with_proved_bound(x, n)}
                            for x, n in ((33, 6), (143, 8), (12448819, 24), (5043233, 23))]}


def main():
    assert digest(CHECKPOINT) == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 934
    report = build_certificate()
    report.update({"checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
                   "preserved_non_overview_bindings": 934, "finite_controls": finite_controls()})
    paths = [CHECKPOINT, "lychrelf/binary_waiting_half_rate.py", "lychrelf/binary_backward_padding.py",
             "lychrelf/binary_output_language.py", "lychrelf/binary_waiting_loops.py",
             "lychrelf/binary_variable_returns.py", "docs/binary-waiting-half-rate.md",
             "tests/test_binary_waiting_half_rate.py", "scripts/certify_binary_waiting_half_rate.py",
             "scripts/validate_binary_output_language.py", "scripts/validate_binary_backward_padding.py",
             "docs/binary-waiting-attractor.md", "docs/binary-waiting-loops.md"]
    report["source_hashes"] = {path: digest(path) for path in paths}
    payload = json.dumps(report, separators=(",", ":")).encode()
    (ROOT/OUTPUT).write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({"certificate": OUTPUT, "bytes": len(payload),
                      "invariant_product_states": len(report["invariant_empty_intersection"]["states"]),
                      "finite_controls": {k: v for k, v in report["finite_controls"].items() if k != "named_fates"}}))


if __name__ == "__main__":
    main()
