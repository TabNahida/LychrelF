#!/usr/bin/env python3
"""Produce the fixed-return middle recurrence obstruction certificate."""

import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.binary_middle_recurrence import recurrence_certificate

BOUND_FILES = [
    "lychrelf/binary_middle_recurrence.py",
    "scripts/certify_binary_middle_recurrence.py",
    "scripts/validate_binary_middle_recurrence.py",
    "tests/test_binary_middle_recurrence.py",
    "docs/binary-middle-recurrence.md",
    "lychrelf/binary_buffer_return.py",
    "lychrelf/binary_overflow_schedule.py",
    "lychrelf/binary_zero_buffer.py",
    "lychrelf/exterior_block_lift.py",
    "results/binary_return_compatibility_certificate.json",
]


def main():
    result = recurrence_certificate()
    result["source_hashes"] = {
        name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        for name in BOUND_FILES
    }
    output = ROOT / "results/binary_middle_recurrence_certificate.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"],
                      "layers": len(result["layers"]),
                      "uniform_bound": result["uniform_bound"]}))


if __name__ == "__main__":
    main()
