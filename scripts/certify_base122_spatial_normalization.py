"""Save every reduced carry column and every completed normalized graph."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_spatial_normalization import (
    PERIODS, enumerate_graph, reduced_columns, scope, transition_table,
)
from scripts.validate_base122_spatial_normalization import (
    BOUND_FILES, CERTIFICATE, CHECKPOINT, CHECKPOINT_SHA, verify_old_projection,
)
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3606
    rows = reduced_columns()
    table = transition_table(rows)
    data = scope()
    data['complete_reduced_columns'] = rows
    data['terminal_lift_counts'] = {'1': 2928, '2': 235704}
    data['graphs'] = []
    for period in PERIODS:
        graph = enumerate_graph(period, table)
        assert graph['status'] == 'complete'
        data['graphs'].append(graph)
        print(json.dumps({'period': period, 'vertices': len(graph['vertices']),
                          'edges': len(graph['edges']),
                          'D': graph['maximum_dead_rank'],
                          'R': graph['rank_zero_return_radius']}), flush=True)
    data['old_graph_projection'] = verify_old_projection(data['graphs'])
    data['capped_scout'] = enumerate_graph(10, table)
    assert data['capped_scout']['status'] == 'cap'
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=3606,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(
        (json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'capped_scout': data['capped_scout']}))


if __name__ == '__main__':
    main()
