"""Save exact interval-pulse languages and constructive raw-column paths."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.odd_interval_pulses import control, symbolic_certificate
from scripts.validate_odd_interval_pulses import CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    sys.setrecursionlimit(30000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3350
    bases = [base for base in range(9, 2002, 2) if positive_odd_base(base)]+[2555]
    data = {'schema': 'odd-interval-pulses-v1', 'base_scope': 'all stationary-positive odd b>5',
            'projected_intermediate_cardinality': '(v2(b+5)+1)^q, q<=2',
            'maximum_nonstationary_changed_positions': 4,
            'finite_center_realizability_asserted': False,
            'uniform_temporal_entry_bound_asserted': False,
            'arbitrary_Q_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'symbolic': symbolic_certificate(), 'controls': [control(base) for base in bases],
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3350,
            'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)}}
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'control_bases': len(bases),
                      'patterns': sum(len(row['patterns']) for row in data['controls'])}))


if __name__ == '__main__': main()
