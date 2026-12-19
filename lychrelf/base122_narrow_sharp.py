"""A sharp finite narrow-run bound from complete four-pair propagation.

Deadline ranks are inherited necessary bounds. Full prefix relations retain
coordinates that a shortest-dead-prefix quotient would discard.
"""
import gzip
import json
from pathlib import Path

from .base122_center_images import accepts, frontier, walk
from .base122_recurrent_centers import NARROW, P, paths, radial, step

ROOT = Path(__file__).resolve().parents[1]
TARGET_RUN = 25


def frozen_ranks():
    data = json.loads(gzip.decompress(
        (ROOT/'results/base122_rank_zero_certificate.json.gz').read_bytes()))
    graph = data['refined_graph']
    row = next(row for row in graph['branch_bounds']
               if row['scope'] == 'all' and row['branch'] == 1)
    return {tuple(graph['words'][index]): rank for index, rank in row['ranks']}


def classify_rank(word, ranks):
    matches = [ranks[word[:length]] for length in range(1, len(word)+1)
               if word[:length] in ranks]
    assert len(matches) <= 1, 'the inherited classes must be prefix-free'
    return matches[0] if matches else -1


def exclude(head, ranks):
    current, layers = {head}, []
    for time in range(TARGET_RUN+1):
        endpoints = sorted({(word, output, state) for word in current
                            for output, state in paths(word, NARROW)[-1]})
        following = {output for _, output, _ in endpoints
                     if walk(frontier(), output)
                     and classify_rank(output, ranks) >= TARGET_RUN-time-1}
        layers.append({'time': time, 'minimum_required_rank': TARGET_RUN-time,
                       'words': sorted(current),
                       'image_frontiers': [sorted(walk(frontier(), w))
                                           for w in sorted(current)],
                       'endpoints': endpoints, 'next_words': sorted(following)})
        if not current:
            break
        assert time < TARGET_RUN, 'a surviving target-length path is not excluded'
        current = following
    assert not layers[-1]['words']
    return {'head': head, 'initial_rank': ranks[head], 'layers': layers}


def witness():
    current, rows = (467020636721267015351, 10), []
    while True:
        pairs, middle = radial(*current)
        following = step(*current)
        rows.append({'time': len(rows), 'state': current, 'pairs': pairs,
                     'middle': middle, 'belongs_to_L': accepts(pairs, middle),
                     'rank_zero': pairs[:4] != P,
                     'next_branch': None if following is None else
                         int(step(*current, narrow=True) is not None)})
        if following is None:
            return rows
        assert len(rows) <= 128, 'a capped trace cannot certify its full lifetime'
        current = following


def build():
    ranks = frozen_ranks()
    heads = sorted(word for word, rank in ranks.items() if rank >= TARGET_RUN)
    assert heads == [(199, 109, 129, 115), (199, 109, 129, 117)]
    return {'schema': 'base122-narrow-sharp-v1', 'base': 122,
            'target_run': TARGET_RUN, 'maximum_consecutive_narrow_maps': 24,
            'minimum_width': 8, 'requires_exact_image_language_L': True,
            'requires_rank_zero': True, 'bound_sharp': True,
            'all_width_rank_zero_bound': '24+max(0,8-n)',
            'exclusions': [exclude(head, ranks) for head in heads],
            'witness': witness(),
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'arbitrary_quotient_paths_asserted_realizable': False,
            'uses_solver_unsat_as_proof': False}
