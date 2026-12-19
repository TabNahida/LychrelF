#!/usr/bin/env python3
"""Certify guarded finite return bounds without extending graph budgets."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_guarded_returns import build_certificate

BOUND_FILES = (
    'lychrelf/binary_guarded_returns.py', 'scripts/certify_binary_guarded_returns.py',
    'scripts/validate_binary_guarded_returns.py', 'tests/test_binary_guarded_returns.py',
    'docs/binary-guarded-return-bounds.md', 'results/guard_checkpoint_verification.json',
    'results/binary_flexible_returns_certificate.json.gz',
    'results/binary_flexible_returns_validation.json',
    'scripts/validate_binary_flexible_returns.py',
    'results/binary_short_padding_certificate.json.gz', 'results/binary_short_padding_validation.json',
)


def main():
    certificate = build_certificate()
    certificate['source_hashes'] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                                    for name in BOUND_FILES}
    payload = (json.dumps(certificate, separators=(',', ':')) + '\n').encode()
    (ROOT / 'results/binary_guarded_returns_certificate.json.gz').write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({'all_middle_bounds': [batch['all_middle_return_bound'] for batch in certificate['batches']],
                      'guarded_bounds': [batch['guarded_return_bound'] for batch in certificate['batches']]}))


if __name__ == '__main__':
    main()
