"""Produce complete periodic carry graphs and their finite-return certificate."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_periodic_interfaces import GRAPH, build, compile_graphs
from scripts.validate_base122_periodic_interfaces import (
    BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA,
)
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3480
    raw = compile_graphs()
    (ROOT/GRAPH).write_bytes(gzip.compress(raw, mtime=0))
    data = build(raw)
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3480,
                graph_artifact=GRAPH,
                graph_artifact_sha256=sha256((ROOT/GRAPH).read_bytes()).hexdigest(),
                graph_uncompressed_digest={'algorithm': 'sha256', 'hex': sha256(raw).hexdigest()},
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(
        (json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE,
                      'periods': data['completed_periods'],
                      'rank_zero_return_radii': [r['rank_zero_return_radius'] for r in data['records']]}))


if __name__ == '__main__':
    main()
