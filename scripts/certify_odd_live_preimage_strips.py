"""Certify exact lift alignment and the genuine final base-five exception."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_repeated_preimage_strips import second_predecessor_graph, language_root, switching_witness
from lychrelf.odd_live_preimage_strips import (
    aligned_second_predecessor_graph, dead_endpoint_inequalities, first_switch_landmarks,
)
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_live_preimage_strips import CHECKPOINT, CHECKPOINT_SHA, BOUND_FILES, CERTIFICATE


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def build_certificate(maximum_base=1001):
    rows = []
    for base in range(5, maximum_base+1, 2):
        if not positive_odd_base(base):
            continue
        controls = []
        for avoid in (False, True):
            original = second_predecessor_graph(base, avoid)
            graph = aligned_second_predecessor_graph(base, avoid)
            dag = LanguageDAG(base)
            full, aligned = language_root(original, dag), language_root(graph, dag)
            assert not dag.difference(aligned, full)
            assert aligned == full if base > 5 else dag.difference(full, aligned)
            switches = complete = 0
            for phase, edges in enumerate(original['edges']):
                for source, _, _, target in edges:
                    old = original['layers'][phase][source][2]
                    new = original['layers'][phase+1][target][2]
                    if old[3] != new[2]:
                        switches += 1
                        complete += int(phase+1 == len(original['edges']) and target in original['accepting'])
            core = {key: graph[key] for key in ('layers', 'edges', 'accepting')}
            controls.append({'avoid_stationary_intermediate': avoid,
                'states': sum(map(len, graph['layers'])), 'edges': sum(map(len, graph['edges'])),
                'maximum_layer_states': max(map(len, graph['layers'])),
                'accepted_words': dag.count(aligned), 'unrestricted_accepted_words': dag.count(full),
                'removed_second_switch_edges': switches,
                'accepted_final_second_switch_edges': complete,
                'graph_sha256': sha256(encode(core)).hexdigest()})
            if base == 5:
                controls[-1]['final_switch_witness'] = switching_witness(original, 'second')
            for name in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
                getattr(LanguageDAG, name).cache_clear()
        rows.append({'base': base, 'pair_count': len(graph['pattern']),
                     'first_switch_landmarks': first_switch_landmarks(base), 'controls': controls})
    return {'schema': 'odd-live-preimage-strips-v1', 'maximum_control_base': maximum_base,
            'second_switch_has_no_successor_all_qualifying_bases': True,
            'complete_second_switch_exception_base': 5,
            'exact_integer_strip_for_all_qualifying_bases_above_five': True,
            'first_switch_landmark_bound_above_five': 4,
            'candidate_carry_height_bound': 40,
            'phase_state_bound_above_five': 160,
            'avoidance_phase_state_bound_above_five': 320,
            'dead_endpoint_inequalities': dead_endpoint_inequalities(),
            'arbitrary_inverse_depth_asserted': False,
            'finite_center_realizability_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'all_base_conclusion_from_finite_sampling': False, 'bases': rows}


def main():
    sys.setrecursionlimit(10000)
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    preserved = preserve(json.loads((ROOT/CHECKPOINT).read_text()))
    assert preserved == 1351
    data = build_certificate()
    data.update(checkpoint=CHECKPOINT, checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=preserved,
                source_hashes={name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(encode(data), mtime=0))
    print(json.dumps({'certificate': CERTIFICATE,
                      'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
                      'control_bases': len(data['bases'])}))


if __name__ == '__main__':
    main()
