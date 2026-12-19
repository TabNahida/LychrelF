"""Save the complete center-image recognizer and constructive finite witnesses."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.base122_center_images import build_certificate
from scripts.validate_base122_center_images import CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE,BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve

if __name__=='__main__':
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==3122
    data=build_certificate()
    data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3122,
                source_hashes={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'dfa':data['dfa']}))
