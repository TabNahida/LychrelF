"""Save exact controls for the all-base three-height inverse-language theorem."""
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_auxiliary_growth import inverse_edges as old_inverse
from lychrelf.odd_repeated_preimage_strips import (
    inverse_edges, second_predecessor_graph, language_root, switching_witness,
)
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_repeated_preimage_strips import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def local_controls():
    rows = []
    for base in range(3, 22, 2):
        digest, edges, cases = sha256(), 0, 0
        for flags in product((0, 1), repeat=4):
            for pending in range(base):
                state = flags+(pending,)
                for output in range(2*base-1):
                    found = inverse_edges(base, state, output)
                    assert found == old_inverse(base, state, output)
                    digest.update(encode((state, output, found))+b'\n')
                    edges += len(found)
                    cases += 1
        rows.append({'base': base, 'state_output_cases': cases,
                     'local_edges': edges, 'sha256': digest.hexdigest()})
        old_inverse.cache_clear()
    return rows


def summarize(graph, count):
    core = {key: graph[key] for key in ('layers', 'edges', 'accepting')}
    return {'avoid_stationary_intermediate': graph['avoids_stationary_intermediate'],
            'states': sum(map(len, graph['layers'])),
            'edges': sum(map(len, graph['edges'])),
            'maximum_layer_states': max(map(len, graph['layers'])),
            'accepted_words': count,
            'graph_sha256': sha256(encode(core)).hexdigest(),
            'switch_witnesses': {kind: switching_witness(graph, kind)
                                 for kind in ('first', 'second')}}


def clear_languages():
    for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
        getattr(LanguageDAG, name).cache_clear()
    old_inverse.cache_clear()


def build_certificate(maximum_base=1001):
    rows = []
    for base in range(5, maximum_base+1, 2):
        if not positive_odd_base(base):
            continue
        walk = root_cycle(base)
        dag = LanguageDAG(base)
        stationary = dag.singleton([row['input_symbol'] for row in walk])
        one = dag.preimage(stationary)
        controls = []
        for avoid in (False, True):
            graph = second_predecessor_graph(base, avoid)
            expected = dag.preimage(dag.difference(one, stationary) if avoid else one)
            actual = language_root(graph, dag)
            assert actual == expected
            controls.append(summarize(graph, dag.count(actual)))
        landmarks = []
        m, modulus = base//2, 2*base+7
        for i, row in enumerate(walk):
            c, d, _, _, k = row['state']
            r = k+d-c
            if r in {0, 2*m, m-2, m-1, m, m+1, m+2}:
                code = 4*row['coordinate'] % modulus
                assert code in {sign*x % modulus for sign in (-1, 1)
                                for x in (3, 5, 6, 7, 9, 11)}
                landmarks.append([i, code])
        assert len(landmarks) <= 12
        rows.append({'base': base, 'pair_count': len(walk),
                     'critical_sites': [[i, row['class']] for i, row in enumerate(walk)
                                        if row['second_sum'] == base-1],
                     'candidate_switch_landmarks': landmarks,
                     'controls': controls})
        clear_languages()
    return {'schema': 'odd-repeated-preimage-strips-v1',
            'maximum_control_base': maximum_base,
            'local_controls': local_controls(), 'bases': rows,
            'height_invariant': [-1, 0, 1],
            'fixed_output_carry_state_bound': 16,
            'second_predecessor_phase_bound': 192,
            'intermediate_avoidance_phase_bound': 384,
            'switch_landmarks_per_root_block_bound': 12,
            'unbounded_height_escape_systems': 64,
            'all_positive_odd_bases_theorem': True,
            'all_temporal_ranks_bounded_asserted': False,
            'finite_center_realizability_asserted': False,
            'all_critical_growth_cycles_excluded_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    sys.setrecursionlimit(10000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1315,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest()
                               for name in sorted(BOUND_FILES)})
    name = 'results/odd_repeated_preimage_strips_certificate.json.gz'
    (ROOT/name).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': name, 'control_bases': len(data['bases']),
                      'critical_bases': sum(bool(row['critical_sites']) for row in data['bases']),
                      'local_cases': sum(row['state_output_cases'] for row in data['local_controls'])}))


if __name__ == '__main__':
    main()
