"""Save exact compressed prefix languages for critical odd delayed stripping."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.critical_odd_growth import build_certificate
from scripts.validate_critical_odd_growth import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1248
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=1248,
        source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    name = 'results/critical_odd_growth_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'bases': [row['base'] for row in data['bases']],
        'certificate_nodes': sum(len(row['nodes']) for row in data['bases']),
        'entry_delays': [row['maximum_entry_delay'] for row in data['bases']],
        'minimum_initial_widths': [row['minimum_initial_width_for_positive_depth'] for row in data['bases']]}))


if __name__ == '__main__':
    main()
