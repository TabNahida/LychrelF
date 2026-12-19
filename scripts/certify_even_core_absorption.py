#!/usr/bin/env python3
"""Save exact finite languages for even absorption and quaternary cycle exclusion."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.even_core_absorption import build_certificate

BOUND_FILES = (
    'docs/even-core-absorption.md', 'lychrelf/even_core_absorption.py',
    'scripts/certify_even_core_absorption.py', 'scripts/validate_even_core_absorption.py',
    'tests/test_even_core_absorption.py', 'results/descent_checkpoint_verification.json',
    'docs/core-endpoint-dynamics.md', 'docs/odd-core-descent.md',
    'lychrelf/odd_core_descent.py', 'lychrelf/plateau_backward_languages.py',
    'scripts/validate_odd_core_descent.py', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_plateau_boundary_termination.py', 'scripts/validate_plateau_backward_languages.py',
)


def main():
    certificate = build_certificate()
    certificate['source_hashes'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in BOUND_FILES}
    data = (json.dumps(certificate, separators=(',', ':'))+'\n').encode()
    (ROOT/'results/even_core_absorption_certificate.json.gz').write_bytes(gzip.compress(data, mtime=0))
    print(json.dumps({'quaternary_normalized_core_cycles_excluded': True,
                      'quaternary_all_width_termination_asserted': False}))


if __name__ == '__main__':
    main()
