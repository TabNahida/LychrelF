"""Write complete recurrent-prefix and escape-quotient certificates."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_recurrent_centers import build_certificate
from scripts.validate_base122_recurrent_centers import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE
from scripts.validate_binary_guarded_returns import preserve

if __name__ == '__main__':
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3122
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3122,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    raw = (json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(raw, mtime=0))
    print(json.dumps({'certificate': CERTIFICATE,
                      'dead_states': len(data['dead_prefix_quotient']['words']),
                      'maximum_rank': data['maximum_dead_prefix_rank']}))
