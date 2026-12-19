"""Record all-width critical-head laws and complete finite carry products."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.critical_head_defects import CHECKPOINT, CHECKPOINT_SHA, certificate
from scripts.validate_binary_guarded_returns import preserve

BOUND_FILES = (
    'docs/critical-head-defects.md',
    'lychrelf/critical_head_defects.py',
    'scripts/certify_critical_head_defects.py',
    'scripts/validate_critical_head_defects.py',
    'tests/test_critical_head_defects.py',
)


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1212
    data = certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1212,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in BOUND_FILES})
    path = ROOT/'results/critical_head_defects_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)),
                      'literal_controls': sum(sum(row['branch_counts'].values()) for row in data['literal_controls']),
                      'product_layer_states': sum(row['state_count'] for case in data['image_predecessor_products'] for row in case['layers']),
                      'backward_persistence_bases': data['backward_persistence_bases'],
                      'base122_backward_persistence': data['base122_backward_persistence']}))


if __name__ == '__main__':
    main()
