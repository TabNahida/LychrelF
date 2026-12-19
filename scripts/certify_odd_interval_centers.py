"""Save complete finite-center witnesses for every frozen interval control."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_interval_centers import build
from scripts.validate_odd_interval_centers import (
    BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA, read_prior,
)
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3408
    read_prior()
    data = build()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3408,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(
        (json.dumps(data, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'control_bases': len(data['controls']),
                      'patterns': sum(len(row['patterns']) for row in data['controls'])}))


if __name__ == '__main__':
    main()
