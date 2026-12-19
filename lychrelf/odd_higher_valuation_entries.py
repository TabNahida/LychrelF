"""A literal fourth-entry witness and complete prefix upper bound in base 3507."""
from itertools import product

from .auxiliary_stationary_rays import q_step, root_cycle
from .odd_auxiliary_growth import ROOTS, inverse_edges

BASE = 3507
EMPTY_PRODUCTS = ((2, 2, 686), (3, 3, 684), (1, 4, 692))


def scope():
    return {'schema': 'odd-higher-valuation-entries-v1', 'base': BASE,
            'pair_count': 696, 'critical_count': 1, 'valuation_b_plus_5': 3,
            'critical_phase': 681, 'initial_width_scope': 'n>=1392',
            'entry_time_bound_conditional_on_entry': 4, 'sharp_for_this_base': True,
            'witness_initial_width': 1393, 'witness_first_entry_time': 4,
            'fifth_avoiding_prefix_language_empty': True,
            'fourth_avoiding_prefix_language_nonempty': True,
            'all_trajectories_enter_S_asserted': False,
            'uniform_nu_three_bound_asserted': False,
            'short_width_entry_bound_asserted': False,
            'global_minimum_witness_width_asserted': False,
            'arbitrary_Q_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def interval_word(walk, size):
    length, m = len(walk), BASE//2
    sites = [i for i, row in enumerate(walk) if row['second_sum'] == BASE-1]
    assert sites == [681] and length == 696
    if size not in (1, 2, 3):
        raise ValueError('a nonzero interval length from one to three is required')
    i = sites[0]
    height = [0]*(length+1)
    for j in range(i-size+1, i+1):
        height[j] = (2*walk[i]['state'][0]-1)*(-1)**(i-j)
    return [row['input_symbol']+m*(height[j]+height[j+1]) for j, row in enumerate(walk)]


def stack_edges(stack, output):
    if not stack:
        yield (), ()
        return
    for x, target in inverse_edges(BASE, stack[0], output):
        for tail, inputs in stack_edges(stack[1:], x):
            yield (target,)+tail, (x,)+inputs


class LayerArchive:
    """Intern row states and stacks; retain every reachable layer explicitly."""
    def __init__(self):
        self.rows, self.stacks, self.layers = [], [], []
        self.row_index, self.stack_index = {}, {}

    def append(self, states):
        layer = []
        for stack in sorted(states):
            ids = []
            for row in stack:
                if row not in self.row_index:
                    self.row_index[row] = len(self.rows)
                    self.rows.append(row)
                ids.append(self.row_index[row])
            key = tuple(ids)
            if key not in self.stack_index:
                self.stack_index[key] = len(self.stacks)
                self.stacks.append(key)
            layer.append(self.stack_index[key])
        self.layers.append(layer)

    def data(self):
        return {'row_states': self.rows, 'stack_rows': self.stacks, 'layers': self.layers}


def empty_product(walk, size, depth, first_empty):
    word = interval_word(walk, size)
    states = set(product(ROOTS, repeat=depth))
    archive = LayerArchive()
    archive.append(states)
    for symbol in word:
        states = {target for stack in states for target, _ in stack_edges(stack, symbol)}
        archive.append(states)
        if not states:
            break
    assert len(archive.layers)-1 == first_empty and not states
    inverse_edges.cache_clear()
    return {'interval_length': size, 'inverse_depth': depth,
            'required_output_word': word, 'first_empty_phase': first_empty,
            'layer_counts': [len(layer) for layer in archive.layers], **archive.data()}


def center_addition(word, incoming, outgoing):
    result, carry = [], incoming
    for a, b in zip(word, reversed(word)):
        carry, digit = divmod(a+b+carry, BASE)
        result.append(digit)
    assert carry == outgoing
    return result


def fourth_entry(walk):
    pulse = interval_word(walk, 1)
    states = set(product(ROOTS, repeat=3))
    parents = []
    for symbol in pulse:
        following = {}
        for stack in sorted(states):
            for target, inputs in stack_edges(stack, symbol):
                following.setdefault(target, (stack, inputs))
        parents.append(following)
        states = set(following)
    terminal = ((1,0,0,0,1), (0,0,1,1,871), (0,0,0,0,826))
    assert terminal in states
    current, paths, words = terminal, [terminal], [[], [], []]
    for layer in reversed(parents):
        source, inputs = layer[current]
        for word, symbol in zip(words, inputs):
            word.append(symbol)
        current = source
        paths.append(current)
    paths.reverse()
    words = [word[::-1] for word in words]
    stationary = [row['input_symbol'] for row in walk]
    prefixes = words[::-1]+[pulse, stationary]
    carries = [[stack[row] for stack in paths] for row in (2, 1, 0)]
    reference = [row['state'] for row in walk]+[walk[-1]['target_state']]
    bits = [(x-y)//(BASE//2)+1-q[1] for x, y, q in zip(pulse, stationary, reference)]+[0]
    bottom = [(q[0], q[1], 1 if j == 0 else bits[j-1], bits[j],
               q[4]+q[1]-q[0]-(1 if j == 0 else bits[j-1])+bits[j])
              for j, q in enumerate(reference)]
    carries.append(bottom)
    centers = [[232]]
    for path in carries:
        a, d, e, f, p = path[-1]
        first = center_addition(centers[-1], a, d)
        centers.append(center_addition(first, e, f)+[p])
    low = [min(x, BASE-1) for x in prefixes[0]]
    digits = low+centers[0]+[x-y for x, y in zip(prefixes[0], low)][::-1]
    value = 0
    for digit in reversed(digits):
        value = BASE*value+digit
    width, stages, flags = len(digits), [digits], []
    length = len(walk)
    for t in range(5):
        current = stages[-1]
        radial = [current[j]+current[-j-1] for j in range(length)]
        assert radial == prefixes[t] and current[length:len(current)-length] == centers[t]
        flags.append(radial == stationary)
        if t == 4:
            break
        result = q_step(value, width, BASE)
        assert result is not None
        value, width = result
        remainder, digits = value, []
        for _ in range(width):
            remainder, digit = divmod(remainder, BASE)
            digits.append(digit)
        assert remainder == 0
        stages.append(digits)
    assert flags == [False, False, False, False, True]
    inverse_edges.cache_clear()
    return {'source_to_target_prefixes': prefixes, 'carry_paths': carries,
            'center_stages': centers, 'literal_digit_stages': stages,
            'prefix_flags': flags, 'first_entry_time': 4, 'initial_width': 1393}


def build():
    walk = root_cycle(BASE)
    return {**scope(), 'stationary_word': [row['input_symbol'] for row in walk],
            'stationary_states': [row['state'] for row in walk]+[walk[-1]['target_state']],
            'empty_products': [empty_product(walk, *case) for case in EMPTY_PRODUCTS],
            'literal_witness': fourth_entry(walk)}
