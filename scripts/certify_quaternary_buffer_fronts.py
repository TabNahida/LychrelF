"""Freeze complete finite-defect graphs for the explicit quaternary buffers."""

import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_buffer_fronts import build_certificate
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/even_core_checkpoint_verification.json'
CHECKPOINT_SHA = 'f0aba0f28fafe3c203de7f72b7cd9360e683ca54aa65e53a78fcb56862ec18e5'
SOURCES = (
    'lychrelf/quaternary_buffer_fronts.py', 'scripts/certify_quaternary_buffer_fronts.py',
    'scripts/validate_quaternary_buffer_fronts.py', 'tests/test_quaternary_buffer_fronts.py',
    'docs/quaternary-buffer-fronts.md', 'lychrelf/stationary_plateau_buffers.py',
    'lychrelf/radial_plateau.py', 'scripts/validate_binary_guarded_returns.py',
    'docs/stationary-plateau-buffers.md', 'docs/one-digit-plateaus.md',
    'results/stationary_plateau_buffers_certificate.json.gz',
    'results/stationary_plateau_buffers_validation.json', CHECKPOINT,
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1040
    certificate = build_certificate()
    certificate.update({'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
                        'preserved_non_overview_bindings': 1040,
                        'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                          for name in SOURCES}})
    path = ROOT/'results/quaternary_buffer_fronts_certificate.json.gz'
    path.write_bytes(gzip.compress(json.dumps(certificate, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bytes': path.stat().st_size,
                      'sha256': sha256(path.read_bytes()).hexdigest(),
                      'front_states': len(certificate['front_graph']['states']),
                      'front_edges': len(certificate['front_graph']['edges']),
                      'terminal_states': len(certificate['terminal_graph']['states']),
                      'terminal_edges': len(certificate['terminal_graph']['edges'])}))


if __name__ == '__main__':
    main()
