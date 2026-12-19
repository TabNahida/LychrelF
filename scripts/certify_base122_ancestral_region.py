"""Produce and bind the delayed-ancestry recurrent-region certificate."""
import gzip
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.base122_ancestral_region import build
from scripts.validate_base122_ancestral_region import CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE,FILES,digest,read
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert digest(CHECKPOINT)==CHECKPOINT_SHA
    assert preserve(read(CHECKPOINT))==3350
    data=build();data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=3350,source_hashes={p:digest(p) for p in sorted(FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'certificate_sha256':digest(CERTIFICATE)}))


if __name__=='__main__':main()
