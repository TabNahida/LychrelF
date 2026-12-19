"""Bind complete adaptive rank-zero graphs and their frozen mathematical inputs."""
import gzip,json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.base122_rank_zero import build
from scripts.validate_base122_rank_zero import CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE,FILES,digest
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert digest(ROOT/CHECKPOINT)==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==3292
    data=build();data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=3292,source_hashes={name:digest(ROOT/name) for name in sorted(FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'certificate_sha256':digest(ROOT/CERTIFICATE)}))


if __name__=='__main__': main()
