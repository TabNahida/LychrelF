#!/usr/bin/env python3
"""Certify the all-width three-zero prefix carry theorem."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_zero_guard import build_certificate

BOUND_FILES = [
    "lychrelf/binary_zero_guard.py", "scripts/certify_binary_zero_guard.py",
    "scripts/validate_binary_zero_guard.py", "tests/test_binary_zero_guard.py",
    "docs/binary-zero-guard-prefix.md", "lychrelf/binary_completed_returns.py",
    "docs/binary-reinjection-structure.md", "results/binary_reinjection_structure_certificate.json",
    "results/lattice_checkpoint_verification.json",
]


def main():
    result = build_certificate()
    result["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in BOUND_FILES}
    (ROOT / "results/binary_zero_guard_certificate.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"states": len(result["graph"]["states"]),
                      "edges": sum(map(len, result["graph"]["successors"])),
                      "identity_inputs": result["identity_controls"]["inputs"]}))


if __name__ == "__main__":
    main()
