"""Save bounded exact controls for the arbitrary-depth coordinate theorem."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_auxiliary_growth import inverse_edges as old_inverse
from lychrelf.odd_repeated_preimage_strips import language_root
from lychrelf.odd_depth_transfer_invariants import build_chain, first_bad_naive_lift
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_depth_transfer_invariants import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def build():
    rows, witnesses = [], []
    for base in range(5, 1002, 2):
        if not positive_odd_base(base):
            continue
        controls = []
        for avoid in (False, True):
            maximum = 7 if avoid and base == 51 else 4 if avoid and base in (5, 767) else 3
            graphs = build_chain(base, maximum, avoid)
            dag = LanguageDAG(base)
            stationary = dag.singleton(graphs[2]['pattern'])
            language = dag.preimage(stationary)
            language = dag.preimage(dag.difference(language, stationary) if avoid else language)
            assert language_root(graphs[2], dag) == language
            for depth in range(3, maximum+1):
                graph = graphs[depth]
                language = dag.preimage(dag.difference(language, stationary) if avoid else language)
                assert language_root(graph, dag) == language
                core = {key: graph[key] for key in ('layers', 'edges', 'accepting', 'pattern')}
                controls.append({'avoid': avoid, 'depth': depth,
                    'states': sum(map(len, graph['layers'])), 'edges': sum(map(len, graph['edges'])),
                    'maximum_layer_states': max(map(len, graph['layers'])),
                    'maximum_absolute_H': max([abs(state[2]) for layer in graph['layers'] for state in layer] or [0]),
                    'maximum_absolute_K': max([abs(state[3]) for layer in graph['layers'] for state in layer] or [0]),
                    'odd_lift_edge_occurrences': graph['odd_lift_edge_occurrences'],
                    'accepted_words': dag.count(language), 'graph_sha256': sha256(encode(core)).hexdigest()})
            if avoid and base in (5, 51):
                witness = first_bad_naive_lift(base, graphs)
                assert witness is not None
                witnesses.append(witness)
            for method in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
                getattr(LanguageDAG, method).cache_clear()
            old_inverse.cache_clear()
        rows.append({'base': base, 'pair_count': len(graphs[2]['pattern']), 'controls': controls})
    return {'schema': 'odd-depth-transfer-invariants-v1', 'maximum_control_base': 1001,
            'bases': rows, 'naive_lift_witnesses': witnesses,
            'all_fixed_inverse_depths_theorem': True, 'base_unbounded_coordinate_bounds': True,
            'first_carry_rigidity_class': 'b=1 mod 4, b>5',
            'unbounded_even_half_bad_carry_systems': 320,
            'uniform_bound_on_inverse_depth_asserted': False,
            'finite_center_realizability_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    sys.setrecursionlimit(10000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1389
    data = build()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1389,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    path = ROOT/'results/odd_depth_transfer_invariants_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'control_bases': len(data['bases']),
                      'graphs': sum(len(row['controls']) for row in data['bases'])}))


if __name__ == '__main__':
    main()
