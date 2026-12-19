"""Save the complete recurrent-interface closure and finite-center ranks."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.quaternary_recurrent_interfaces import build_certificate
from scripts.validate_quaternary_period_collapse import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE
from scripts.validate_binary_guarded_returns import preserve

if __name__ == '__main__':
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1351
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1351,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    raw = (json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(raw, mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'profiles': data['interfaces']['profile_count'],
                      'carry_arcs': data['interfaces']['total_saved_arcs']}))
