"""Produce all-even-base Q ray evidence with explicit finite control scopes."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_even_stationarity import build_certificate
from scripts.validate_auxiliary_even_stationarity import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1127
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1127,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    name = 'results/auxiliary_even_stationarity_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'graphs': len(data['finite_census']['complete_graphs']),
                      'rays': len(data['finite_census']['rays']),
                      'exact_paddings': len(data['finite_census']['paddings']),
                      'literal_controls': data['padding_controls']['controls']}))


if __name__ == '__main__':
    main()
