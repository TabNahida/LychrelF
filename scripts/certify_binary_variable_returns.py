#!/usr/bin/env python3
"""Save exact arbitrary-gap closure and the all-width projection barrier."""

import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_variable_returns import build_certificate

BOUND_FILES = [
    "lychrelf/binary_variable_returns.py",
    "scripts/certify_binary_variable_returns.py",
    "scripts/validate_binary_variable_returns.py",
    "tests/test_binary_variable_returns.py",
    "docs/binary-variable-returns.md",
    "lychrelf/binary_middle_recurrence.py",
    "lychrelf/binary_buffer_return.py",
    "lychrelf/binary_zero_buffer.py",
    "lychrelf/binary_overflow_schedule.py",
    "lychrelf/exterior_block_lift.py",
    "scripts/validate_binary_middle_recurrence.py",
    "results/binary_return_compatibility_certificate.json",
    "results/binary_middle_recurrence_certificate.json",
    "docs/binary-buffer-return.md",
    "docs/binary-zero-buffer-barrier.md",
]


def main():
    certificate = build_certificate()
    certificate["source_hashes"] = {
        name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in BOUND_FILES
    }
    path = ROOT / "results/binary_variable_returns_certificate.json"
    path.write_text(json.dumps(certificate, indent=2) + "\n")
    print(json.dumps({"lift_status": certificate["variable_lifts"]["status"],
                      "complete_lift_width": len(certificate["variable_lifts"]["layers"]),
                      "profile_statuses": [row["status"] for row in certificate["zero_gap_profiles"]],
                      "projection_samples": len(certificate["projection_samples"])}))


if __name__ == "__main__":
    main()
