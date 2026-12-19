"""Certify the uniform noncritical odd-base growth obstruction."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.odd_noncritical_growth import symbolic_certificate, finite_controls
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/transport_checkpoint_verification.json'
CHECKPOINT_SHA='26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
FILES=(CHECKPOINT,'docs/odd-noncritical-growth.md','lychrelf/odd_noncritical_growth.py',
       'scripts/certify_odd_noncritical_growth.py','scripts/validate_odd_noncritical_growth.py',
       'tests/test_odd_noncritical_growth.py','lychrelf/odd_auxiliary_growth.py',
       'lychrelf/auxiliary_stationary_rays.py','scripts/validate_binary_guarded_returns.py',
       'scripts/validate_binary_flexible_returns.py')


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1212
    data={'schema':'odd-noncritical-growth-v1',
          'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
          'preserved_non_overview_bindings':1212,
          'source_hashes':{name:sha256((ROOT/name).read_bytes()).hexdigest() for name in FILES},
          'symbolic_carry_invariant':symbolic_certificate(),
          'finite_controls':finite_controls(),
          'all_noncritical_positive_odd_bases_growth_obstruction_proved':True,
          'all_bases_nine_modulo_ten_growth_obstruction_proved':True,
          'all_finite_widths_and_times_and_return_lengths':True,
          'critical_bases_classified_by_this_growth_theorem':False,
          'all_Q_orbits_terminate_asserted':False,
          'ordinary_lychrel_existence_asserted':False,
          'finite_base_sampling_used_as_proof':False}
    name='results/odd_noncritical_growth_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':name,'symbolic_counts':data['symbolic_carry_invariant']['counts'],
                      'finite_control_bases':data['finite_controls']['bases']}))


if __name__=='__main__':main()
