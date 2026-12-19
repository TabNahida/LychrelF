"""Save complete small-base stationary-ray and robust-buffer carry certificates."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.stationary_plateau_buffers import build_certificate

SOURCES = ('lychrelf/stationary_plateau_buffers.py', 'scripts/certify_stationary_plateau_buffers.py',
           'scripts/validate_stationary_plateau_buffers.py', 'tests/test_stationary_plateau_buffers.py',
           'docs/stationary-plateau-buffers.md', 'lychrelf/binary_overflow_schedule.py',
           'docs/one-digit-plateaus.md', 'docs/plateau-backward-languages.md',
           'docs/plateau-boundary-termination.md', 'results/descent_checkpoint_verification.json')

def main():
    report = build_certificate()
    report['source_hashes'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES}
    path = ROOT/'results/stationary_plateau_buffers_certificate.json.gz'
    path.write_bytes(gzip.compress(json.dumps(report, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bytes': path.stat().st_size,
                      'sha256': sha256(path.read_bytes()).hexdigest(),
                      'unbounded_finite_plateau_bases': report['unbounded_finite_plateau_bases']}))

if __name__ == '__main__':
    main()
