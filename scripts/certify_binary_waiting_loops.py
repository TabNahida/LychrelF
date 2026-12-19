#!/usr/bin/env python3
"""Produce the actual waiting-loop and reset-recovery certificate."""

import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_waiting_loops import build_certificate

BOUND_FILES = [
    "lychrelf/binary_waiting_loops.py",
    "scripts/certify_binary_waiting_loops.py",
    "scripts/validate_binary_waiting_loops.py",
    "tests/test_binary_waiting_loops.py",
    "docs/binary-waiting-loops.md",
    "lychrelf/binary_variable_returns.py",
    "lychrelf/binary_zero_buffer.py",
    "docs/binary-variable-returns.md",
    "docs/binary-core-dynamics.md",
    "docs/long-core-returns.md",
    "results/binary_variable_returns_certificate.json",
]


def main():
    result = build_certificate()
    result["source_hashes"] = {
        name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in BOUND_FILES
    }
    (ROOT / "results/binary_waiting_loops_certificate.json").write_text(json.dumps(result, indent=2) + "\n")
    classification = result["classification"]
    print(json.dumps({"family_samples": len(result["family_samples"]),
                      "classification_totals": classification["totals"],
                      "cycles": len(classification["cycles"]),
                      "maximum_normalized_width": classification["maximum_normalized_width_visited"]}))


if __name__ == "__main__":
    main()
