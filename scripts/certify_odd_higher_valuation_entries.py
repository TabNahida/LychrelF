"""Save complete obstruction layers and a reproducible literal four-map witness."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_higher_valuation_entries import build
from scripts.validate_odd_higher_valuation_entries import CHECKPOINT, CHECKPOINT_SHA, CERTIFICATE, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3544
    data = build()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3544,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    # Compact JSON keeps complete interned layer tables reasonably small.
    payload = (json.dumps(data, separators=(',', ':'))+'\n').encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'empty_products': 3,
                      'literal_first_entry_time': 4, 'uncompressed_bytes': len(payload)}))


if __name__ == '__main__':
    main()
