"""Save the unbounded affine proof and finite stationary buffer controls."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.stationary_base_family import build_certificate

SOURCES = ('lychrelf/stationary_base_family.py', 'scripts/certify_stationary_base_family.py',
           'scripts/validate_stationary_base_family.py', 'tests/test_stationary_base_family.py',
           'docs/stationary-base-family.md', 'lychrelf/stationary_plateau_buffers.py',
           'lychrelf/binary_overflow_schedule.py', 'scripts/validate_stationary_plateau_buffers.py',
           'scripts/validate_binary_flexible_returns.py', 'scripts/validate_binary_guarded_returns.py',
           'docs/stationary-plateau-buffers.md', 'docs/one-digit-plateaus.md',
           'results/even_core_checkpoint_verification.json')


def main():
    report = build_certificate()
    report['source_hashes'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES}
    path = ROOT/'results/stationary_base_family_certificate.json.gz'
    path.write_bytes(gzip.compress(json.dumps(report, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bytes': path.stat().st_size,
                      'sha256': sha256(path.read_bytes()).hexdigest(),
                      'symbolic_cells': len(report['symbolic_cells']),
                      'finite_instances': len(report['finite_instances'])}))


if __name__ == '__main__':
    main()
