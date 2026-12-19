"""Save exact pulse-language projections and a reached third-lift defect."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.odd_rigid_depth_pulses import control, quotient_defect_witness
from lychrelf.odd_rigid_depth_symbolic import symbolic_certificate
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_rigid_depth_pulses import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES


def main():
    sys.setrecursionlimit(20000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3122
    bases = [b for b in range(9, 1002, 4) if positive_odd_base(b)]+[1205]
    data = {'schema': 'odd-rigid-depth-pulses-v1',
            'exact_intermediate_word_count_theorem': '2^q, q<=2; all stationary-positive b=1 mod4 above5',
            'nonstationary_pulses_have_no_S_predecessor': True,
            'uniform_third_avoidance_emptiness_asserted': False,
            'finite_center_realizability_asserted': False, 'ordinary_lychrel_existence_asserted': False,
            'symbolic': symbolic_certificate(), 'controls': [control(base) for base in bases],
            'quotient_defect_witness': quotient_defect_witness(),
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3122,
            'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)}}
    path = ROOT/'results/odd_rigid_depth_pulses_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'control_bases': len(bases)}))


if __name__ == '__main__': main()
