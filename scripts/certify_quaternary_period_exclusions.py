#!/usr/bin/env python3
"""Write exact quaternary Q growth-period exclusion carry graphs."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_period_exclusions import build_certificate

CHECKPOINT = 'results/rigidity_checkpoint_verification.json'
CHECKPOINT_SHA = '7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273'
SOURCES = (
    'lychrelf/quaternary_period_exclusions.py',
    'scripts/certify_quaternary_period_exclusions.py',
    'scripts/validate_quaternary_period_exclusions.py',
    'tests/test_quaternary_period_exclusions.py',
    'docs/quaternary-period-exclusions.md',
    'lychrelf/quaternary_auxiliary_defects.py',
    'scripts/validate_quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
    'docs/quaternary-auxiliary-normalization.md',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    record = build_certificate()
    record.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                  preserved_non_overview_bindings=1248,
                  source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in SOURCES})
    path = ROOT/'results/quaternary_period_exclusions_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(record, sort_keys=True, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)),
                      'periods': [{key: row[key] for key in (
                          'period', 'state_count', 'transition_count',
                          'accepting_center_labels', 'complement_accepting_center_labels')}
                                 for row in record['periods']]}))


if __name__ == '__main__':
    main()
