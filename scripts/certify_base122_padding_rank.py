"""Certify backward padding rigidity and its decreasing return-graph rank."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_padding_rank import build_certificate
from scripts.validate_base122_padding_rank import BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA
from scripts.validate_binary_guarded_returns import preserve

if __name__ == '__main__':
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3214
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3214,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE,
                      'all_positive_half_block_return_cycles_excluded': True,
                      'all_broad_orbits_terminate_asserted': False}))
