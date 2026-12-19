#!/usr/bin/env python3
"""Write the visible-return and core-reinjection interface certificate."""
import hashlib
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_completed_returns import build_certificate

BOUND_FILES = [
    "lychrelf/binary_completed_returns.py",
    "scripts/certify_binary_completed_returns.py",
    "scripts/validate_binary_completed_returns.py",
    "tests/test_binary_completed_returns.py",
    "docs/binary-completed-returns.md",
    "lychrelf/binary_waiting_loops.py",
    "lychrelf/binary_variable_returns.py",
    "lychrelf/binary_zero_buffer.py",
    "lychrelf/binary_buffer_return.py",
    "docs/binary-waiting-loops.md",
    "results/binary_waiting_loops_certificate.json",
    "results/binary_middle_recurrence_certificate.json",
]

def main():
    result = build_certificate()
    result["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                               for name in BOUND_FILES}
    path = ROOT / "results/binary_completed_returns_certificate.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"controls": len(result["controls"]),
                      "reinjections": len(result["reset_reinjections"])}))

if __name__ == "__main__":
    main()
