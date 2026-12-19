#!/usr/bin/env python3
"""Certify local premises for temporal limits and bounded-head obstructions."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_temporal_limits import build_certificate

CHECKPOINT = 'results/rigidity_checkpoint_verification.json'
CHECKPOINT_SHA = '7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273'
SOURCES = (
    'lychrelf/quaternary_temporal_limits.py',
    'scripts/certify_quaternary_temporal_limits.py',
    'scripts/validate_quaternary_temporal_limits.py',
    'tests/test_quaternary_temporal_limits.py',
    'docs/quaternary-temporal-limits.md',
    'docs/quaternary-auxiliary-embedding-obstruction.md',
    'docs/quaternary-auxiliary-normalization.md',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1248,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    name = 'results/quaternary_temporal_limits_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, sort_keys=True, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'local_edges': sum(len(row['complete_edges']) for row in data['local_classes']),
                      'finite_prefix_controls': data['finite_prefix_controls']}))


if __name__ == '__main__':
    main()
