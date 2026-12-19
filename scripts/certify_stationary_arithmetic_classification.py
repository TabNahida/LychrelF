"""Save exact symbolic carry certificates and bounded stationary controls."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.stationary_arithmetic_classification import build_certificate

SOURCES=(
    'docs/stationary-arithmetic-classification.md','lychrelf/stationary_arithmetic_classification.py',
    'scripts/certify_stationary_arithmetic_classification.py',
    'scripts/validate_stationary_arithmetic_classification.py','tests/test_stationary_arithmetic_classification.py',
    'lychrelf/stationary_base_family.py','lychrelf/stationary_plateau_buffers.py',
    'lychrelf/binary_overflow_schedule.py','scripts/validate_stationary_base_family.py',
    'scripts/validate_stationary_plateau_buffers.py','scripts/validate_binary_flexible_returns.py',
    'scripts/validate_binary_guarded_returns.py','docs/stationary-base-family.md',
    'docs/stationary-plateau-buffers.md','docs/one-digit-plateaus.md',
    'results/radial_checkpoint_verification.json')


def main():
    report=build_certificate()
    assert sha256((ROOT/report['checkpoint']).read_bytes()).hexdigest()==report['checkpoint_sha256']
    report['source_hashes']={name:sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES}
    path=ROOT/'results/stationary_arithmetic_classification_certificate.json.gz'
    path.write_bytes(gzip.compress(json.dumps(report,separators=(',',':')).encode(),mtime=0))
    print(json.dumps({'certificate':str(path.relative_to(ROOT)),'bytes':path.stat().st_size,
                      'sha256':sha256(path.read_bytes()).hexdigest(),
                      'live_state_cells':len(report['live_state_cells']),
                      'even_transition_cells':len(report['even_transition_cells']),
                      'positive_buffers':len(report['finite_positive_buffers'])}))


if __name__=='__main__':
    main()
