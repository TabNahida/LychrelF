#!/usr/bin/env python3
"""Write the exact Q growth automaton and its explicitly bounded controls."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_auxiliary_defects import build_certificate

CHECKPOINT = 'results/auxiliary_checkpoint_verification.json'
CHECKPOINT_SHA = '659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
SOURCES = (
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/certify_quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
    'tests/test_quaternary_auxiliary_defects.py',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1169,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    path = ROOT/'results/quaternary_auxiliary_defects_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, sort_keys=True, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)),
                      'dfa_states': data['dfa']['state_count'], 'count_widths': [0, 40]}))


if __name__ == '__main__':
    main()
