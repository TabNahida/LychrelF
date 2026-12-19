#!/usr/bin/env python3
"""Write the complete quaternary Q period-four carry graph certificate."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_period_four import build_certificate

CHECKPOINT = 'results/closure_checkpoint_verification.json'
CHECKPOINT_SHA = '8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980'
SOURCES = (
    'lychrelf/quaternary_period_four.py',
    'scripts/quaternary_period_four.cpp',
    'scripts/certify_quaternary_period_four.py',
    'scripts/validate_quaternary_period_four.py',
    'tests/test_quaternary_period_four.py',
    'docs/quaternary-period-four.md',
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-period-exclusions.md',
    'docs/quaternary-auxiliary-normalization.md',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1277,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    path = ROOT/'results/quaternary_period_four_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)),
                      'certificate_sha256': sha256(path.read_bytes()).hexdigest(),
                      **{key: value for key, value in data['graph'].items()
                         if key not in ('roots', 'states', 'transitions', 'terminal_masks')}}))


if __name__ == '__main__':
    main()
