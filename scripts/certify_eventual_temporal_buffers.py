"""Produce complete two-phase graphs and six eventual radial buffer certificates."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.eventual_temporal_buffers import build_certificate
from scripts.validate_eventual_temporal_buffers import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    data = build_certificate()
    data.update({'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
                 'preserved_non_overview_bindings': 1068,
                 'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                   for name in sorted(BOUND_FILES)}})
    path = 'results/eventual_temporal_buffers_certificate.json.gz'
    (ROOT/path).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': path, 'certificate_sha256': sha256((ROOT/path).read_bytes()).hexdigest(),
                      'new_bases': data['new_unbounded_finite_plateau_bases'],
                      'two_phase_graphs': len(data['complete_two_phase_graphs']),
                      'buffer_graphs': len(data['buffer_graphs'])}))


if __name__ == '__main__':
    main()
