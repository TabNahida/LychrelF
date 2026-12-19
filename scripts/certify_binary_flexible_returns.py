#!/usr/bin/env python3
"""Produce complete free-carry recurrence obstructions for gaps zero and one."""
import gzip
import hashlib
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_flexible_returns import build_certificate

BOUND_FILES = [
    "lychrelf/binary_flexible_returns.py", "scripts/certify_binary_flexible_returns.py",
    "scripts/validate_binary_flexible_returns.py", "tests/test_binary_flexible_returns.py",
    "docs/binary-flexible-returns.md", "lychrelf/binary_completed_returns.py",
    "lychrelf/binary_middle_recurrence.py", "lychrelf/binary_overflow_schedule.py",
    "lychrelf/binary_zero_buffer.py", "docs/binary-completed-returns.md",
    "results/binary_completed_returns_certificate.json",
    "results/binary_middle_recurrence_certificate.json",
]


def main():
    result = build_certificate()
    result["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                               for name in BOUND_FILES}
    path = ROOT / "results/binary_flexible_returns_certificate.json.gz"
    path.write_bytes(gzip.compress((json.dumps(result, separators=(",", ":")) + "\n").encode(), mtime=0))
    print(json.dumps({"batches": [{"gaps": b["gaps"], "layers": len(b["layers"]),
                                  "uniform_bound": b["uniform_bound"],
                                  "refined_initial_width_bound": b["refined_initial_width_bound"]} for b in result["batches"]],
                      "compressed_bytes": path.stat().st_size}))


if __name__ == "__main__":
    main()
