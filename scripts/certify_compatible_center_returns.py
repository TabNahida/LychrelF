"""Save exact full-boundary transport and independently replayable controls."""
from hashlib import sha256
import gzip,json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.compatible_center_returns import build_certificate
from scripts.validate_compatible_center_returns import CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE,BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1389
    data=build_certificate()
    data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1389,
                source_hashes={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'finite_sources':sum(r['sources'] for r in data['finite_controls'])}))


if __name__=='__main__':main()
