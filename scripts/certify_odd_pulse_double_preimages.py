"""Save the uniform odd-pulse obstruction and exact finite control graphs."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.odd_pulse_double_preimages import control, symbolic_certificate
from lychrelf.odd_rigid_depth_pulses import quotient_defect_witness
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_pulse_double_preimages import CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE, BOUND_FILES


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3214
    data = {'schema': 'odd-pulse-double-preimages-v1',
            'uniform_nonstationary_pulse_double_preimage_emptiness': True,
            'uniform_third_avoidance_emptiness': True,
            'inverse_prefix_languages_stabilize_at_depth': 2,
            'base_class': 'stationary-positive b=1 mod4 above5',
            'all_reached_third_prefixes_have_zero_quotient': False,
            'all_width_finite_center_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'symbolic': symbolic_certificate(),
            'controls': [control(base) for base in range(9, 2002, 4) if positive_odd_base(base)],
            'dead_reached_prefix_witness': quotient_defect_witness(185),
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3214,
            'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)}}
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'control_bases': len(data['controls']),
                      'critical_bases': sum(bool(row['critical_sites']) for row in data['controls']),
                      'exact_graphs': sum(len(row['nonstationary_patterns']) for row in data['controls'])}))


if __name__ == '__main__':
    main()
