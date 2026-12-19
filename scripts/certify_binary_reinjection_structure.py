#!/usr/bin/env python3
"""Produce exact-center controls, modular invariants, and explicit frontiers."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_reinjection_structure import build_certificate

BOUND_FILES = [
    "lychrelf/binary_reinjection_structure.py", "scripts/certify_binary_reinjection_structure.py",
    "scripts/validate_binary_reinjection_structure.py", "tests/test_binary_reinjection_structure.py",
    "docs/binary-reinjection-structure.md", "lychrelf/binary_completed_returns.py",
    "lychrelf/binary_waiting_loops.py", "docs/binary-return-carry-language.md",
    "results/binary_return_carry_language_certificate.json", "results/resolution_checkpoint_verification.json",
]


def main():
    data = build_certificate()
    data["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in BOUND_FILES}
    (ROOT / "results/binary_reinjection_structure_certificate.json").write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({"schema": data["schema"], "radial_probe": data["capped_radial_probe"]}))


if __name__ == "__main__":
    main()
