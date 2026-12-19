"""Save the all-base one-step Q predecessor theorem's checkable evidence."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.odd_stationary_preimages import build_certificate
from scripts.validate_odd_stationary_preimages import CHECKPOINT,CHECKPOINT_SHA,BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1277
    data=build_certificate()
    data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=1277,
        source_hashes={name:sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    name='results/odd_stationary_preimages_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':name,'finite_control_bases':len(data['finite_controls']),
                      'excluded_violation_systems':data['symbolic']['excluded_violation_systems']}))


if __name__=='__main__':
    main()
