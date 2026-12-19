"""Save a uniform constant-center delayed-entry family and its minimal width."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.base767_sharp_delay import build_certificate
from scripts.validate_base767_sharp_delay import CHECKPOINT,CHECKPOINT_SHA,BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=1315,
        source_hashes={name:sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    name = 'results/base767_sharp_delay_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':name,'width132_nodes':len(data['width132_exclusion']['nodes']),
        'unary_layer_sizes':[len(row['states']) for row in data['family']['unary_layers']]}))


if __name__ == '__main__':
    main()
