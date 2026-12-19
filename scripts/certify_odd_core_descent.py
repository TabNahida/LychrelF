"""Produce finite certificates for all-width ternary and quinary core termination."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_core_descent import build_certificate

SOURCES = ('lychrelf/odd_core_descent.py', 'scripts/certify_odd_core_descent.py',
           'docs/odd-core-descent.md', 'scripts/validate_odd_core_descent.py',
           'tests/test_odd_core_descent.py', 'lychrelf/plateau_backward_languages.py',
           'lychrelf/plateau_boundary_termination.py', 'lychrelf/binary_overflow_schedule.py',
           'scripts/probe_plateau_forward_images.py', 'scripts/validate_plateau_backward_languages.py',
           'scripts/validate_plateau_boundary_termination.py', 'docs/core-endpoint-dynamics.md',
           'docs/one-digit-plateaus.md', 'results/plateau_boundary_termination_certificate.json.gz',
           'results/plateau_boundary_termination_validation.json',
           'results/plateau_checkpoint_verification.json')

def main():
    certificate = build_certificate()
    certificate['source_hashes'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES}
    path = ROOT/'results/odd_core_descent_certificate.json.gz'
    path.write_bytes(gzip.compress(json.dumps(certificate, separators=(',', ':')).encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'bytes': path.stat().st_size,
                      'sha256': sha256(path.read_bytes()).hexdigest(), 'termination_bases': [3, 5]}))

if __name__ == '__main__':
    main()
