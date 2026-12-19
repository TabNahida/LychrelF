#!/usr/bin/env python3
"""Certify the finite-state reduction for every finite quaternary Q seed."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_auxiliary_normalization import build_certificate

CHECKPOINT = 'results/transport_checkpoint_verification.json'
CHECKPOINT_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
SOURCES = (
    'lychrelf/quaternary_auxiliary_normalization.py',
    'scripts/certify_quaternary_auxiliary_normalization.py',
    'scripts/validate_quaternary_auxiliary_normalization.py',
    'docs/quaternary-auxiliary-normalization.md',
    'tests/test_quaternary_auxiliary_normalization.py',
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1212,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    name = 'results/quaternary_auxiliary_normalization_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, sort_keys=True, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'prefix_states': len(data['prefix_graph']['words']),
                      'infinite_necessary_prefixes': len(data['prefix_graph']['live'])}))


if __name__ == '__main__':
    main()
