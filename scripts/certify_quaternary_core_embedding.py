"""Freeze the quaternary core embedding and both complete flank graphs."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_core_embedding import build_certificate
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/radial_checkpoint_verification.json'
CHECKPOINT_SHA = '1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c'
SOURCES = (
    'lychrelf/quaternary_core_embedding.py',
    'scripts/certify_quaternary_core_embedding.py',
    'scripts/validate_quaternary_core_embedding.py',
    'tests/test_quaternary_core_embedding.py',
    'docs/quaternary-core-embedding.md',
    'docs/long-core-returns.md', 'docs/one-digit-plateaus.md',
    'lychrelf/radial_plateau.py', 'scripts/validate_binary_guarded_returns.py', CHECKPOINT,
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1068
    certificate = build_certificate()
    certificate.update({'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
                        'preserved_non_overview_bindings': 1068,
                        'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                          for name in SOURCES}})
    path = ROOT/'results/quaternary_core_embedding_certificate.json.gz'
    path.write_bytes(gzip.compress(json.dumps(certificate, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bytes': path.stat().st_size,
                      'sha256': sha256(path.read_bytes()).hexdigest(),
                      'graphs': {name: {'states': len(certificate[name]['states']),
                                        'edges': len(certificate[name]['edges'])}
                                 for name in ('short_graph', 'long_graph')}}))


if __name__ == '__main__':
    main()
