"""Save the complete base-1535 basin, entry horizons, and all-width sharp family."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base1535_growth import build_certificate
from scripts.validate_base1535_growth import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3408
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=3408,
        source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    name = 'results/base1535_growth_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'basin_nodes': len(data['base_result']['nodes']),
        'entry_nodes': sum(len(row['nodes']) for row in data['entry_exclusions']),
        'family_prefix_layers': len(data['family']['prefix_layers']),
        'zero_center_fixed_point': [data['family']['repeat_from'], data['family']['repeat_at']]}))


if __name__ == '__main__': main()
