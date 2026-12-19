"""Lossless normalized carries and complete selected-period spatial graphs."""
from collections import deque

BASE = 122
P = (199, 109, 129, 116)
S = P + tuple(242 - x for x in P)
PERIODS = tuple(range(1, 10)) + (11, 12)
ROOT = 83  # (a,d,e,r)=(1,1,0,9)


def endpoint_swap(value, base=BASE):
    """Swap -1 and base; fix the remaining normalized pending digits."""
    if not -1 <= value <= base:
        raise ValueError('Normalized pending digit outside its domain')
    return base if value == -1 else -1 if value == base else value


def decode(code):
    return code & 1, code >> 1 & 1, code >> 2 & 1, (code >> 3) - 1


def encode(a, d, e, r):
    return a + 2*d + 4*e + 8*(r+1)


def terminal_bits(code):
    _, _, e, r = decode(code)
    return tuple(f for f in (0, 1) if 0 <= r-e+f < BASE)


def paired_step(code, x, y):
    """Return (target, selected source f), or None, for a paired label."""
    if not 0 <= x <= 242 or not 0 <= y <= 242 or not terminal_bits(code):
        return None
    a, d, e, r = decode(code)
    argument = 242-r-y
    if not -1 <= argument <= 122:
        return None
    following = endpoint_swap(argument)
    A, low_first = divmod(x+a, BASE)
    answers = []
    for D in (0, 1):
        high_first = x+D-BASE*d
        if not 0 <= high_first < BASE:
            continue
        total = low_first+high_first
        E, _ = divmod(total+e, BASE)
        numerator = total+E-following
        f, remainder = divmod(numerator, BASE)
        if remainder or f not in (0, 1) or not 0 <= r-e+f < BASE:
            continue
        target = encode(A, D, E, following)
        if terminal_bits(target):
            answers.append((target, f))
    assert len(answers) <= 1
    return answers[0] if answers else None


def reduced_columns():
    """Generate without enumerating target F; each row retains selected f."""
    rows = []
    for q in range(992):
        if not terminal_bits(q):
            continue
        a, d, e, r = decode(q)
        for x in range(243):
            A, u = divmod(x+a, BASE)
            for D in (0, 1):
                v = x+D-BASE*d
                if not 0 <= v < BASE:
                    continue
                total = u+v
                E, low = divmod(total+e, BASE)
                for f in terminal_bits(q):
                    following = total+E-BASE*f
                    target = encode(A, D, E, following)
                    if -1 <= following <= 122 and terminal_bits(target):
                        y = 242-low-(r-e+f)
                        rows.append((q, x, target, y, f))
    return sorted(rows)


def lift_words(source, output):
    """All raw broad-root lifts of a nonempty prescribed paired prefix."""
    if len(source) != len(output) or not source:
        raise ValueError('Two equal nonzero prefix lengths are required')
    code, selected = ROOT, []
    for x, y in zip(source, output):
        step = paired_step(code, x, y)
        if step is None:
            return ()
        target, f = step
        a, d, e, r = decode(code)
        selected.append(a+2*d+4*e+8*f+16*(r-e+f))
        code = target
    a, d, e, r = decode(code)
    return tuple(tuple(selected)+(a+2*d+4*e+8*f+16*(r-e+f),)
                 for f in terminal_bits(code))


def canonical(word):
    rotated = [word[r:]+word[:r] for r in range(len(word))]
    least = min(rotated)
    return least, rotated.index(least)


def transition_table(rows):
    table = [[[] for _ in range(243)] for _ in range(992)]
    for q, x, target, y, _ in rows:
        table[q][x].append((y, target))
    return table


def enumerate_graph(period, table, cap=100000):
    """A cap exit is returned explicitly and never classified as a graph."""
    root = (ROOT,)*period
    discovered, pending, complete = {root}, [root], {}
    for q in pending:
        edges = []
        def advance(t, first, current, targets, word):
            if t == period:
                if current == first:
                    target, rotation = canonical(targets)
                    edges.append((target, word, rotation))
                    if target not in discovered:
                        discovered.add(target)
                        pending.append(target)
                return
            for y, target in table[q[t]][current]:
                advance(t+1, first, y, targets+(target,), word+(current,))
        for x in range(243):
            advance(0, x, x, (), ())
        complete[q] = sorted(edges)
        if len(discovered) > cap:
            return {'period': period, 'status': 'cap', 'cap': cap,
                    'discovered_vertices': len(discovered),
                    'processed_vertices': len(complete),
                    'processed_edges': sum(len(row) for row in complete.values())}
    vertices = sorted(discovered)
    index = {q: i for i, q in enumerate(vertices)}
    edges = sorted((index[q], index[target], word, rotation)
                   for q, row in complete.items() for target, word, rotation in row)
    return graph_record(period, vertices, index[root], edges)


def graph_record(period, vertices, root, edges):
    outgoing = [[] for _ in vertices]
    predecessors = [[] for _ in vertices]
    for source, target, word, rotation in edges:
        outgoing[source].append((target, word, rotation))
        predecessors[target].append(source)
    degrees = list(map(len, outgoing))
    rank = [0]*len(vertices)
    queue = deque(i for i, value in enumerate(degrees) if not value)
    while queue:
        target = queue.popleft()
        for source in predecessors[target]:
            rank[source] = max(rank[source], rank[target]+1)
            degrees[source] -= 1
            if not degrees[source]:
                queue.append(source)
    ranks = [-1 if degree else rank[i] for i, degree in enumerate(degrees)]
    live = [i for i, rank in enumerate(ranks) if rank == -1]
    live_edges = [edge for edge in edges if ranks[edge[0]] == ranks[edge[1]] == -1]
    assert len(live) == len(live_edges) == 8 and root in live
    vertex, emitted = root, []
    for _ in range(8):
        successors = [edge for edge in live_edges if edge[0] == vertex]
        assert len(successors) == 1
        _, vertex, word, rotation = successors[0]
        assert len(set(word)) == 1 and rotation == 0
        emitted.append(word[0])
    assert vertex == root and tuple(emitted) == S
    all_bits = (1 << period)-1
    layer = {(root, all_bits)}
    layers = [sorted(layer)]
    for symbol in P:
        following = set()
        for source, mask in layer:
            for target, word, rotation in outgoing[source]:
                matching = sum(1 << t for t, x in enumerate(word) if x == symbol)
                mask2 = mask & matching
                mask2 = ((mask2 >> rotation) | (mask2 << (period-rotation))) & all_bits
                following.add((target, mask2))
        layer = following
        layers.append(sorted(layer))
    selected = sorted(v for v, mask in layer if not mask)
    assert all(ranks[v] >= 0 for v in selected)
    selected_maximum = max((ranks[v] for v in selected), default=-1)
    return {'period': period, 'status': 'complete', 'vertices': vertices,
            'root': root, 'edges': edges, 'ranks': ranks,
            'live_vertices': live, 'live_edges': live_edges,
            'maximum_dead_rank': max(ranks),
            'complete_prefix_mask_layers': layers,
            'rank_zero_selected_states': selected,
            'rank_zero_maximum_remaining_rank': selected_maximum,
            'rank_zero_return_radius': max(4, 5+selected_maximum)}


def scope():
    return {'schema': 'base122-spatial-normalization-v1', 'base': BASE,
            'reduced_state': '(a,d,e,r=k+e-f)',
            'endpoint_involution': 'tau(-1)=122,tau(122)=-1,tau(r)=r otherwise',
            'paired_label_next_pending': 'r_next=tau(242-r-y)',
            'normalized_root': ROOT, 'normalized_legal_states': 984,
            'paired_label_deterministic': True,
            'source_f_determined_by_paired_label': True,
            'all_legal_terminal_F_lift': True,
            'nonempty_finite_paired_path_raw_lifts_at_most': 2,
            'infinite_paired_path_raw_lifts_exactly': 1,
            'spatial_quotient_valid_for_every_positive_temporal_period': True,
            'completed_periods': list(PERIODS),
            'classified_periods_not_contiguous': True,
            'all_period_periodic_limits_excluded': False,
            'period_ten_classified': False,
            'all_width_termination_asserted': False,
            'finite_center_acceptance_inferred': False,
            'ordinary_lychrel_existence_asserted': False,
            'periodic_limit_exclusion_for_every_finite_seed': True,
            'periodic_limit_scope': list(PERIODS),
            'rank_zero_return_requires_exact_image_language_L': True,
            'finite_return_source_width_at_least_twice_radius': True,
            'arbitrary_rank_return_radius': '4*(r+1)+D_p+1',
            'stationary_spatial_word': list(S)}
