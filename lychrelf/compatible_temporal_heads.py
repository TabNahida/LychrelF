"""Exact finite temporal-prefix relations in bases with Q-to-P heads.

A closed temporal prefix is necessary for an actual endpoint prefix return.
It does not by itself supply any finite center or infinite Q source.
"""
from collections import deque
from functools import lru_cache
from itertools import product

from .stationary_plateau_buffers import transitions

HEAD122 = (119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60)
RETURN122 = (122,119,125,113,137,90,61)
CASES = ((122,2),(122,3),(26,2))


def complete_graph(base, period):
    """Enumerate every reachable carry tuple, with no state cap."""
    roots = list(product(((0,0,1,0,0),(0,0,1,1,1)), repeat=period))
    states, index, edges = roots[:], {state:i for i,state in enumerate(roots)}, []

    @lru_cache(None)
    def local(state, symbol):
        return tuple(transitions(base, state, symbol))

    for source, row in enumerate(states):
        for initial in range(2*base-1):
            paths = [(initial, (), ())]
            for carry in row:
                paths = [(output, targets+(target,), word+(symbol,))
                         for symbol, targets, word in paths
                         for output, target in local(carry, symbol)]
            for output, target, word in paths:
                if output != initial:
                    continue
                if target not in index:
                    index[target] = len(states)
                    states.append(target)
                edges.append((source,index[target],word))
    assert len(edges) == len(set(edges))
    outgoing, reverse = [[] for _ in states], [[] for _ in states]
    for source,target,word in edges:
        outgoing[source].append((target,word))
        reverse[target].append(source)
    degree, rank = list(map(len,outgoing)), [0]*len(states)
    queue = deque(i for i,d in enumerate(degree) if not d)
    dead = set(queue)
    while queue:
        target = queue.popleft()
        for source in reverse[target]:
            rank[source] = max(rank[source], rank[target]+1)
            degree[source] -= 1
            if not degree[source]:
                dead.add(source)
                queue.append(source)
    live = sorted(set(range(len(states)))-dead)
    ranks = [rank[i] if i in dead else None for i in range(len(states))]
    row = {'base':base,'period':period,'states':states,'starts':list(range(len(roots))),
           'edges':edges,'live_states':live,'dead_path_ranks':ranks,
           'state_count':len(states),'edge_count':len(edges),
           'live_edge_count':sum(s in live and t in live for s,t,_ in edges),
           'complete':True,'state_cap_used':False}
    if base == 122:
        assert all(len(set(word)) == 1 for s,t,word in edges if s in live and t in live)
        layer = {(source,False) for source in row['starts']}
        layers = [sorted(layer)]
        for symbol in HEAD122:
            layer = {(target,wrong or any(x != symbol for x in word))
                     for source,wrong in layer for target,word in outgoing[source]}
            layers.append(sorted(layer))
        bad = sorted({source for source,wrong in layer if wrong})
        assert bad and all(ranks[source] is not None for source in bad)
        row.update(head=HEAD122,bad_prefix_layers=layers,bad_terminal_states=bad,
                   maximum_bad_terminal_rank=max(ranks[source] for source in bad),
                   forcing_radius=18+max(ranks[source] for source in bad),
                   stationary_return_word=RETURN122,
                   all_live_phase_labels_equal=True)
    else:
        assert all(len(set(word)) == 2 for s,t,word in edges if s in live and t in live)
        source = next(s for s in row['starts'] if s in live)
        seen, path = {}, []
        while source not in seen:
            seen[source] = len(path)
            target,word = next((t,w) for t,w in sorted(outgoing[source]) if t in live)
            path.append((source,target,word))
            source = target
        row.update(nonstationary_ray_path=path,ray_cycle_start=seen[source],
                   finite_center_for_ray_asserted=False)
    return row


def build_certificate():
    return {'schema':'compatible-temporal-heads-v1',
            'graphs':[complete_graph(base,period) for base,period in CASES],
            'base122_endpoint_prefix_return_forcing':{'2':50,'3':36},
            'base122_coordinatewise_period_two_or_three_limit_is_stationary':True,
            'base122_such_limits_reduce_to_raw_core_persistence':True,
            'base26_nonstationary_period_two_necessary_ray_exists':True,
            'all_temporal_periods_classified':False,
            'base122_eventual_head_avoidance_excluded':False,
            'finite_center_realization_of_necessary_rays_asserted':False,
            'infinite_finite_Q_seed_asserted':False,
            'ordinary_lychrel_existence_asserted':False}
