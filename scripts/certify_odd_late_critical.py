"""Save constructive third avoiding chains and local dyadic suffixes."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_late_critical import certificate
from scripts.validate_odd_late_critical import CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3408
    data = certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3408,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'local_exponents': len(data['local_controls']),
                      'complete_bases': [row['base'] for row in data['complete_controls']]}))


if __name__ == '__main__': main()
