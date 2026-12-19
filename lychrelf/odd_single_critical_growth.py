"""Exact short-width controls for the uniform single-critical growth theorem."""
from .auxiliary_stationary_rays import positive_odd_base, root_cycle
from .critical_odd_growth import LanguageDAG
from .odd_auxiliary_growth import inverse_edges

BASES = (447,735,767,1007,1047,1511,1535,1671,1695,1911,3071)


def depth_bound(pair_count, width):
    """Apply the proved bound when pair_count belongs to an eligible root."""
    if type(pair_count) is not int or pair_count < 2:
        raise ValueError('an eligible stationary root length of at least two is required')
    if type(width) is not int or width < 0:
        raise ValueError('a nonnegative retained width is required')
    return max(0, 1+(width-2*pair_count)//(2*pair_count-3))


def boundary_record(base, pattern, maps):
    length = len(pattern)
    dag, node = LanguageDAG(base), 1
    width = 2*length-1+maps
    if width % 2:
        node = dag.node((digit,node) for digit in range(base))
    for _ in range(width//2-length):
        node = dag.node((symbol,node) for symbol in range(2*base-1))
    for symbol in reversed(pattern):
        node = dag.node(((symbol,node),))
    roots = [node]
    for source_width in range(width-1,2*length-2,-1):
        node = dag.finite_preimage(node, source_width)
        roots.append(node)
    assert node == 0
    nodes, mapping = dag.export(roots)
    result = {'maps':maps, 'source_width':2*length-1, 'nodes':nodes,
              'roots':[mapping[node] for node in roots],
              'word_counts':[dag.count(node) for node in roots]}
    for method in (dag.union,dag.difference,dag.count,dag.preimage,dag.finite_preimage):
        method.cache_clear()
    inverse_edges.cache_clear()
    return result


def control(base):
    assert positive_odd_base(base) and base>=51 and (base+5)%8==4
    walk = root_cycle(base)
    sites = [i for i,row in enumerate(walk) if row['second_sum']==base-1]
    assert len(sites)==1
    pattern = [row['input_symbol'] for row in walk]
    assert pattern[-1]==base//2 and pattern[-1]%2==1
    return {'base':base, 'pair_count':len(pattern), 'critical_phase':sites[0],
            'stationary_word':pattern,
            'horizons':[boundary_record(base,pattern,t) for t in range(1,5)]}


def scope():
    return {'schema':'odd-single-critical-growth-v1',
            'base_scope':'stationary-positive odd b>=51 with q=1 and v2(b+5)=2',
            'all_initial_widths':True,
            'minimum_initial_width_for_any_S_occurrence':'2*L',
            'minimum_width_attained_at_time_zero':True,
            'conditional_first_entry_bound':3,
            'first_entry_bound_width_scope':'n>=2*L',
            'S_departure_followed_by_return_excluded':True,
            'complete_four_edge_chain_forces_last_predecessor_S':True,
            'depth_theorem':'S-depth d>=1 implies n>=2*L+(2*L-3)*(d-1)',
            'depth_bound':'max(0,1+floor((n-2*L)/(2*L-3)))',
            'mixed_positive_S_block_growth_cycles_excluded':True,
            'sharp_entry_bound_in_infinite_dyadic_subfamily':True,
            'sharp_entry_subfamily_exponents':'k=360*j+9, j>=0',
            'time_three_at_width_2L_in_every_base_asserted':False,
            'depth_bound_claimed_sharp':False,
            'all_trajectories_enter_S_asserted':False,
            'two_critical_sites_asserted':False,
            'other_valuations_asserted':False,
            'arbitrary_Q_termination_asserted':False,
            'ordinary_lychrel_existence_asserted':False,
            'unbounded_implication_is_written_proof':True}


def build():
    import sys
    sys.setrecursionlimit(max(sys.getrecursionlimit(),10000))
    result=scope()
    result['controls']=[control(b) for b in BASES]
    return result
