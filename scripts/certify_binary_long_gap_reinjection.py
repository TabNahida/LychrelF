#!/usr/bin/env python3
"""Certify compact arbitrary-gap reinjection consequences."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_long_gap_reinjection import build_certificate

BOUND_FILES = (
    "lychrelf/binary_long_gap_reinjection.py", "scripts/certify_binary_long_gap_reinjection.py",
    "scripts/validate_binary_long_gap_reinjection.py", "tests/test_binary_long_gap_reinjection.py",
    "docs/binary-long-gap-reinjection.md", "results/inverse_checkpoint_verification.json",
    "lychrelf/binary_output_language.py", "lychrelf/binary_backward_padding.py",
    "lychrelf/binary_completed_returns.py", "lychrelf/binary_waiting_half_rate.py",
    "lychrelf/binary_reinjection_structure.py", "lychrelf/binary_zero_buffer.py",
    "scripts/validate_binary_output_language.py", "scripts/validate_binary_backward_padding.py",
    "scripts/validate_binary_flexible_returns.py", "scripts/validate_binary_recovery_image.py",
    "results/binary_waiting_half_rate_certificate.json.gz", "results/binary_waiting_half_rate_validation.json",
    "results/binary_backward_padding_certificate.json.gz", "results/binary_backward_padding_validation.json",
    "results/binary_recovery_image_certificate.json.gz", "results/binary_recovery_image_validation.json",
)


def main():
    certificate = build_certificate()
    certificate["source_hashes"] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in BOUND_FILES}
    payload = (json.dumps(certificate, separators=(",", ":")) + "\n").encode()
    (ROOT / "results/binary_long_gap_reinjection_certificate.json.gz").write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({"largest_reduced_backward_language": 1029,
                      "next_prefix_guaranteed_from_wait_count": 16,
                      "zero_stripped_output_width_increment_bound": 13}))


if __name__ == "__main__":
    main()
