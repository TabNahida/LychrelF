"""Save the uniform center-reflection proof data and exact finite controls."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.odd_finite_entry import control, local_control, symbolic_embedding, odd_basin_parity_witness
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_finite_entry import CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE, BOUND_FILES


def main():
    sys.setrecursionlimit(30000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3292
    data = {'schema': 'odd-finite-entry-v1',
            'base_class': 'stationary-positive b=1 mod4 above5',
            'exact_width_2L_minus_1_basin_preimage_empty': True,
            'uniform_maximum_entry_delay': 2,
            'minimum_initial_width_for_positive_depth': '2L',
            'depth_bound': 'max(0,1+floor((n-2L)/(2L-2)))',
            'all_defined_times_including_zero': True,
            'mixed_stationary_growth_cycles_excluded': True,
            'arbitrary_Q_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'necessary_prefix_paths_asserted_realizable': False,
            'center_embedding': symbolic_embedding(),
            'odd_basin_parity_witness': odd_basin_parity_witness(),
            'local_controls': [local_control(base) for base in range(2, 14)],
            'controls': [control(base) for base in range(9, 2002, 4) if positive_odd_base(base)],
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3292,
            'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)}}
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'control_bases': len(data['controls']),
                      'saved_language_nodes': sum(len(row['nodes']) for row in data['controls'])}))


if __name__ == '__main__':
    main()
