#!/usr/bin/env python3
"""Produce exact recovery image and language-restricted return graphs."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_recovery_image import build_certificate

BOUND_FILES = (
    "lychrelf/binary_recovery_image.py", "scripts/certify_binary_recovery_image.py",
    "scripts/validate_binary_recovery_image.py", "tests/test_binary_recovery_image.py",
    "docs/binary-recovery-image.md", "results/padding_checkpoint_verification.json",
    "lychrelf/binary_output_language.py", "scripts/validate_binary_output_language.py",
    "lychrelf/binary_flexible_returns.py", "lychrelf/binary_guarded_returns.py",
    "lychrelf/binary_overflow_schedule.py", "lychrelf/binary_zero_buffer.py",
    "lychrelf/binary_completed_returns.py", "scripts/validate_binary_guarded_returns.py",
    "scripts/validate_binary_flexible_returns.py", "results/binary_flexible_returns_certificate.json.gz",
    "results/binary_guarded_returns_validation.json", "results/binary_backward_padding_validation.json",
)


def main():
    certificate = build_certificate()
    certificate["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in BOUND_FILES}
    payload = (json.dumps(certificate, separators=(",", ":")) + "\n").encode()
    (ROOT / "results/binary_recovery_image_certificate.json.gz").write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({"image_dfa_states": 448, "all_middle_return_bounds":
                     [batch.get("all_middle_return_bound") for batch in certificate["batches"]]}))


if __name__ == "__main__":
    main()
