"""Save exact base-767 prefix basins and finite entry languages."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.critical_odd_growth import LanguageDAG, analyze
from scripts.validate_base767_growth import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve


def entry_exclusion(pattern, maps):
    dag, width, node = LanguageDAG(767), 131+maps, 1
    if width % 2:
        node = dag.node((x, node) for x in range(767))
    for _ in range(width//2-len(pattern)):
        node = dag.node((x, node) for x in range(1533))
    for x in reversed(pattern):
        node = dag.node(((x, node),))
    roots = [node]
    for source_width in range(width-1, 130, -1):
        node = dag.finite_preimage(node, source_width)
        roots.append(node)
    assert node == 0
    nodes, ids = dag.export(roots)
    return {'maps': maps, 'source_width': 131, 'nodes': nodes,
            'roots': [ids[root] for root in roots],
            'word_counts': [dag.count(root) for root in roots]}


def build_certificate():
    row = analyze(767)
    return {'schema': 'base767-growth-v1', 'base_result': row,
        'entry_exclusions': [entry_exclusion(row['stationary_pattern'], t) for t in range(1, 5)],
        'proved_minimum_initial_width': 132,
        'depth_theorem': 'S-depth k>=1 implies n>=132+129*(k-1)',
        'mixed_block_count_growth_cycles_excluded': True,
        'width131_necessary_basin_boundary_is_not_realized_by_S_entry': True,
        'arbitrary_Q_orbit_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'all_critical_odd_bases_without_base_bound_asserted': False}


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1277
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
        preserved_non_overview_bindings=1277,
        source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    name = 'results/base767_growth_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'basin_nodes': len(data['base_result']['nodes']),
                     'exact_entry_exclusion_nodes': sum(len(row['nodes']) for row in data['entry_exclusions'])}))


if __name__ == '__main__':
    main()
