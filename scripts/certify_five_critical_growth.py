"""Save the finite prefix-rank certificate and exact central boundary controls."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.five_critical_growth import build_certificate
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/transport_checkpoint_verification.json'
CHECKPOINT_SHA = '26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6'
SOURCES = (CHECKPOINT, 'docs/five-critical-growth.md', 'lychrelf/five_critical_growth.py',
    'scripts/certify_five_critical_growth.py', 'scripts/validate_five_critical_growth.py',
    'tests/test_five_critical_growth.py', 'docs/auxiliary-stationary-rays.md',
    'docs/odd-auxiliary-growth.md', 'lychrelf/auxiliary_stationary_rays.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py')


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1212
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=1212,
        source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES})
    name = 'results/five_critical_growth_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'vertices': len(data['graph']['words']),
        'edges': len(data['graph']['edges']), 'maximum_rank': data['graph']['maximum_rank'],
        'boundary_sources': data['boundary']['source_count'], 'depth_bound': data['depth_bound']['formula']}))


if __name__ == '__main__':
    main()
