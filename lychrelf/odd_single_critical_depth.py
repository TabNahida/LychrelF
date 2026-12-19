"""Unbounded local obstruction to fourth entry at one nu=2 critical site."""
from itertools import product

from .auxiliary_stationary_rays import positive_odd_base, root_cycle
from .odd_auxiliary_growth import ROOTS, inverse_edges


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(k, row):
    return tuple(k*x for x in row)


def constant(k):
    return (0, k)


def nonnegative(domain, expression):
    """Intersect an integer interval with a*t+c>=0, without a t cutoff."""
    lo, hi = domain
    a, c = expression
    if a > 0:
        lo = max(lo, (-c+a-1)//a)
    elif a < 0:
        bound = c//(-a)
        hi = bound if hi is None else min(hi, bound)
    elif c < 0:
        return None
    return None if hi is not None and lo > hi else (lo, hi)


def bounded(domain, expression, upper):
    domain = nonnegative(domain, expression)
    return None if domain is None else nonnegative(domain, add(upper, scale(-1, expression)))


def inverse_column(base, state, output, domain):
    a, d, e, f, p = state
    for A, D, E, F in product((0, 1), repeat=4):
        twice = add(output, scale(-1, p), constant(-a-D-e), scale(A+d+E, base))
        # An odd coefficient would require another parameter parity split.
        assert twice[0] % 2 == 0
        if twice[1] % 2:
            continue
        x = tuple(v//2 for v in twice)
        u = add(x, constant(a), scale(-A, base))
        v = add(x, constant(D), scale(-d, base))
        low = add(u, v, constant(e), scale(-E, base))
        pending = add(u, v, constant(F), scale(-f, base))
        top = add(base, constant(-1))
        allowed = bounded(domain, x, scale(2, top))
        for digit in (p, u, v, low, pending):
            if allowed is not None:
                allowed = bounded(allowed, digit, top)
        if allowed is not None:
            yield x, (A, D, E, F, pending), allowed


def insert(graph, state, interval):
    """Canonical union of exact integer intervals for one affine state."""
    pieces = graph.setdefault(state, [])+[interval]
    pieces.sort()
    merged = []
    for lo, hi in pieces:
        if merged and (merged[-1][1] is None or lo <= merged[-1][1]+1):
            old_lo, old_hi = merged.pop()
            merged.append((old_lo, None if old_hi is None or hi is None else max(old_hi, hi)))
        else:
            merged.append((lo, hi))
    graph[state] = merged


def pull_stack(base, stack, output, domain):
    if not stack:
        yield (), domain
        return
    for symbol, target, allowed in inverse_column(base, stack[0], output, domain):
        for tail, final in pull_stack(base, stack[1:], symbol, allowed):
            yield (target,)+tail, final


def local_case(residue, depth, interval_length):
    if residue not in range(3, 64, 4) or (depth, interval_length) not in ((2, 2), (3, 1)):
        raise ValueError('one of the 32 complete symbolic cases is required')
    m = (64, residue)
    base = add(scale(2, m), constant(1))
    domain = ((25-residue+63)//64, None)
    r = [tuple(v//4 for v in add(scale(7, m), constant(3))),
         tuple(v//2 for v in add(m, constant(-1))), m, constant(0),
         add(scale(2, m), constant(-1)), constant(4),
         add(scale(2, m), constant(-10)), constant(22)]
    heights = [0, int(interval_length == 2), -1, 0, 0, 0, 0, 0]
    graph = {}
    for bits in product((0, 1), repeat=depth+1):
        stack = []
        for j in range(depth):
            e, f = (bits[-1] if j == depth-1 else 0), bits[j]
            stack.append((1, 1, e, f, add(r[0], constant(-e+f))))
        insert(graph, tuple(stack), domain)
    layers = [graph]
    for j in range(7):
        output = add(r[j], r[j+1], scale(heights[j]+heights[j+1], m))
        following = {}
        for stack, intervals in graph.items():
            for allowed in intervals:
                for target, final in pull_stack(base, stack, output, allowed):
                    insert(following, target, final)
        graph = following
        layers.append(graph)
    assert not graph
    return {'residue': residue, 'depth': depth, 'interval_length': interval_length,
            'parameter_domain': domain,
            'reference_normalized': r, 'heights': heights,
            'state_domain_counts': [sum(map(len, layer.values())) for layer in layers],
            'layers': [[{'stack': stack, 'domains': domains} for stack, domains in sorted(layer.items())]
                       for layer in layers]}


def whole_control(base):
    walk, m = root_cycle(base), base//2
    sites = [i for i, row in enumerate(walk) if row['second_sum'] == base-1]
    assert len(sites) == 1 and (base+5) % 8 == 4
    i = sites[0]
    sign = 2*walk[i]['state'][0]-1
    stationary = [row['input_symbol'] for row in walk]
    cases = []
    def pull(stack, y):
        if not stack:
            yield ()
            return
        for x, q in inverse_edges(base, stack[0], y):
            for tail in pull(stack[1:], x):
                yield (q,)+tail
    for depth, length in ((2, 2), (3, 1)):
        height = [0]*(len(walk)+1)
        for j in range(i-length+1, i+1):
            height[j] = sign*(-1)**(i-j)
        word = [s+m*(height[j]+height[j+1]) for j, s in enumerate(stationary)]
        states = set(product(ROOTS, repeat=depth))
        counts = [len(states)]
        for y in word:
            states = {q for stack in states for q in pull(stack, y)}
            counts.append(len(states))
            if not states:
                break
        assert len(counts)-1 == i+5 and counts[-1] == 0
        cases.append({'depth': depth, 'interval_length': length, 'layer_counts': counts})
        inverse_edges.cache_clear()
    return {'base': base, 'pair_count': len(walk), 'critical_phase': i,
            'critical_class': walk[i]['class'], 'cases': cases}


def build():
    bases = []
    for base in range(55, 2002, 8):
        if positive_odd_base(base):
            walk = root_cycle(base)
            if sum(row['second_sum'] == base-1 for row in walk) == 1:
                bases.append(base)
    assert bases == [447, 735, 767, 1007, 1047, 1511, 1535, 1671, 1695, 1911]
    return {'schema': 'odd-single-critical-depth-v1',
            'base_scope': 'stationary-positive odd b>=51 with q=1 and v2(b+5)=2',
            'parameter_scope': 'm=64*t+r, r=3,7,...,63, integer t with m>=25',
            'fourth_avoiding_prefix_language_empty': True,
            'entry_time_bound_conditional_on_entry': 3,
            'initial_width_scope': 'n>=2*L',
            'all_trajectories_enter_S_asserted': False,
            'arbitrary_Q_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False,
            'two_critical_sites_asserted': False,
            'other_valuations_asserted': False,
            'symbolic_cases': [local_case(r, d, ell) for d, ell in ((2, 2), (3, 1))
                               for r in range(3, 64, 4)],
            'broader_valuation_local_survivor': {
                'base': 51, 'valuation': 3, 'interval_length': 1,
                'phases': list(range(-3, 6)), 'output_word': [47, 57, 12, 0, 49, 53, 44, 62],
                'root_reachability_asserted': False,
                'stack_path': [
                    [[0,0,1,1,2],[0,0,1,1,2],[0,0,0,0,2]],
                    [[0,1,1,1,45],[0,1,1,1,45],[0,1,0,0,45]],
                    [[1,0,1,1,12],[1,1,1,0,36],[1,1,0,0,49]],
                    [[1,0,1,1,0],[1,0,0,0,13],[1,1,0,0,8]],
                    [[1,0,1,1,0],[0,0,0,1,38],[1,1,0,0,10]],
                    [[0,0,1,1,49],[0,0,1,1,12],[1,0,0,0,21]],
                    [[0,0,1,0,3],[0,1,1,0,14],[0,0,0,0,11]],
                    [[0,0,0,0,40],[1,1,0,0,5],[0,0,0,0,42]],
                    [[0,0,0,0,22],[1,1,0,0,6],[0,1,0,0,11]]]},
            'whole_root_controls': [whole_control(b) for b in bases+[3071, 49151]]}
