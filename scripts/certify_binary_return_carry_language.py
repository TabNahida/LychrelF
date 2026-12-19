#!/usr/bin/env python3
"""Certify an arbitrary-gap carry-language reduction and the gap-two frontier."""
import hashlib
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_return_carry_language import build_certificate
BOUND_FILES = [
    "lychrelf/binary_return_carry_language.py", "scripts/certify_binary_return_carry_language.py",
    "scripts/validate_binary_return_carry_language.py", "tests/test_binary_return_carry_language.py",
    "docs/binary-return-carry-language.md", "lychrelf/binary_completed_returns.py",
    "lychrelf/binary_flexible_returns.py", "lychrelf/binary_zero_buffer.py",
    "docs/binary-completed-returns.md", "docs/binary-flexible-returns.md",
    "results/binary_flexible_returns_certificate.json.gz",
    "results/extension_checkpoint_verification.json",
]

def main():
    result = build_certificate()
    result["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in BOUND_FILES}
    path = ROOT / "results/binary_return_carry_language_certificate.json"
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"macro_edges": len(result["macro_edges"]), "core_states": len(result["core_indices"]),
                      "fixed_gap_two_status": result["fixed_gap_two_probe"]["status"]}))

if __name__ == "__main__":
    main()
