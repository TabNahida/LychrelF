"""Certify the completed base-122 period-four graph and its necessary rays."""
import gzip,json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.compatible_higher_periods import build_certificate,file_digest
from scripts.validate_compatible_higher_periods import CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE,BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert file_digest(ROOT/CHECKPOINT)==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1389
    data=build_certificate()
    data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,preserved_non_overview_bindings=1389,
                source_hashes={name:file_digest(ROOT/name) for name in sorted(BOUND_FILES)})
    raw=json.dumps(data,separators=(',',':')).encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(raw,mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'certificate_sha256':file_digest(ROOT/CERTIFICATE),
                      'states':data['graph']['states_count'],'edges':data['graph']['edges_count']}))


if __name__=='__main__':main()
