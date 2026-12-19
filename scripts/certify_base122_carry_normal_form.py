"""Archive complete raw carry columns, normalized interfaces and no-go minors."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_carry_normal_form import build
from scripts.validate_base122_carry_normal_form import (
    BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA,
)
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3544
    data = build()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3544,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(
        (json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'raw_columns': len(data['complete_raw_columns']),
                      'exterior_cyclic_symbols': len(data['exterior_cyclic_symbols']),
                      'exterior_cyclic_labelled_arcs': len(data['exterior_cyclic_column_indices'])}))


if __name__ == '__main__':
    main()
