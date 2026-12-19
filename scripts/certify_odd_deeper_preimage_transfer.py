"""Save exact deeper carry products and independently replayable witnesses."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle
from lychrelf.stationary_arithmetic_classification import signed_powers
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_auxiliary_growth import inverse_edges as old_inverse
from lychrelf.odd_repeated_preimage_strips import language_root
from lychrelf.odd_deeper_preimage_transfer import chain, event_witness, literal_three_height_counterexample, coaccessible
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_deeper_preimage_transfer import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def critical_bases(maximum=1001):
    return [base for base in range(5, maximum+1, 2) if positive_odd_base(base)
            and 3 in {5*x % (2*base+7) for x in signed_powers(2*base+7)}]


def build():
    rows, witnesses = [], []
    for base in critical_bases():
        maximum = 7 if base == 51 else 4 if base in (5, 767) else 3
        graphs = chain(base, maximum)
        dag = LanguageDAG(base)
        stationary = dag.singleton(graphs[2]['pattern'])
        language = dag.preimage(dag.difference(dag.preimage(stationary), stationary))
        assert language_root(graphs[2], dag) == language
        controls = []
        for depth in range(3, maximum+1):
            graph = graphs[depth]
            language = dag.preimage(dag.difference(language, stationary))
            assert language_root(graph, dag) == language
            assert not dag.contains(language, graph['pattern'])
            live = coaccessible(graph)
            core = {key: graph[key] for key in ('layers', 'edges', 'accepting', 'pattern')}
            controls.append({'depth': depth, 'states': sum(map(len, graph['layers'])),
                'edges': sum(map(len, graph['edges'])), 'maximum_layer_states': max(map(len, graph['layers'])),
                'coaccessible_states': sum(map(len, live)), 'accepted_words': dag.count(language),
                'stationary_word_accepted': False, 'graph_sha256': sha256(encode(core)).hexdigest()})
        rows.append({'base': base, 'pair_count': len(graphs[2]['pattern']), 'controls': controls})
        if base == 51:
            witnesses = [event_witness(base, graphs, 3, 'three_height_failure'),
                         event_witness(base, graphs, 4, 'twelve_landmark_failure')]
        for method in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
            getattr(LanguageDAG, method).cache_clear()
        old_inverse.cache_clear()
    assert all(witnesses)
    return {'schema': 'odd-deeper-preimage-transfer-v1', 'maximum_critical_control_base': 1001,
        'bases': rows, 'prefix_witnesses': witnesses,
        'literal_three_height_counterexample': literal_three_height_counterexample(),
        'third_layer_nonempty_bases': [r['base'] for r in rows if r['controls'][0]['accepted_words']],
        'all_base_rank_bound_asserted': False, 'prefix_landmark_witness_finite_center_asserted': False,
        'ordinary_lychrel_existence_asserted': False}


def main():
    sys.setrecursionlimit(10000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1351
    data = build()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1351,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    path = ROOT/'results/odd_deeper_preimage_transfer_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'critical_bases': len(data['bases']),
                      'third_layer_nonempty_bases': data['third_layer_nonempty_bases']}))


if __name__ == '__main__':
    main()
