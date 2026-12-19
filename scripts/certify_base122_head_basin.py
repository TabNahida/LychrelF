"""Save the exact base-122 critical-head basin and finite boundary proof."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_head_basin import build_certificate, forward_prefix_scout
from scripts.validate_base122_head_basin import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=1315,
        source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)},
        failed_forward_scout=forward_prefix_scout())
    name = 'results/base122_head_basin_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'nodes': len(data['nodes']),
                     'avoiding_counts': data['avoiding_counts'],
                     'boundary_image_count': len(data['boundary_image_words']),
                     'forward_scout': data['failed_forward_scout']}))


if __name__ == '__main__':
    main()
