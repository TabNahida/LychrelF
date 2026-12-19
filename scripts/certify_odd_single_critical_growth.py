"""Certify exact finite boundary controls for the uniform growth deduction."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.odd_single_critical_growth import build
from scripts.validate_odd_single_critical_growth import BOUND_FILES,CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==3544
    data=build()
    data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3544,
                source_hashes={name:sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'control_bases':len(data['controls']),
                      'exact_horizons':sum(len(row['horizons']) for row in data['controls'])}))


if __name__=='__main__':main()
