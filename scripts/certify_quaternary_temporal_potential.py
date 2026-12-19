#!/usr/bin/env python3
"""Produce the all-radius quaternary prefix-potential certificate."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_temporal_potential import build_certificate

CHECKPOINT = 'results/closure_checkpoint_verification.json'
CHECKPOINT_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
SOURCES = (
    'lychrelf/quaternary_temporal_potential.py',
    'scripts/certify_quaternary_temporal_potential.py',
    'scripts/validate_quaternary_temporal_potential.py',
    'tests/test_quaternary_temporal_potential.py',
    'docs/quaternary-temporal-potential.md',
    'lychrelf/quaternary_temporal_limits.py',
    'docs/quaternary-temporal-limits.md',
    'docs/quaternary-auxiliary-normalization.md',
    'docs/stationary-plateau-buffers.md',
    'docs/quaternary-buffer-fronts.md',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1277,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    name = 'results/quaternary_temporal_potential_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, sort_keys=True, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name,
                      'symbolic_envelopes': data['symbolic_weighted_path_envelopes'],
                      'finite_prefix_controls': data['finite_prefix_controls']}))


if __name__ == '__main__':
    main()
