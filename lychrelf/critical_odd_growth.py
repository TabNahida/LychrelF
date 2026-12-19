"""Exact language compression and delayed stripping in eight critical odd bases.

The acyclic automata represent complete languages, not sampled words.
Their temporal and central closures are premises of the all-width proof.
"""
from collections import defaultdict
from functools import lru_cache

from .auxiliary_stationary_rays import root_cycle, q_step, radial_prefix
from .odd_auxiliary_growth import inverse_edges, ROOTS

BASES = (51, 65, 75, 113, 141, 147, 173, 185)


class LanguageDAG:
    """Canonical deterministic acyclic automata for fixed-length words.

    Node zero is the empty language; node one contains the empty word.
    Other nodes are sorted symbol/child pairs with distinct symbols.
    """
    def __init__(self, base):
        self.base = base
        self.nodes = [(), ()]
        self.index = {}

    def node(self, edges):
        key = tuple(sorted((symbol, child) for symbol, child in edges if child))
        if not key:
            return 0
        assert len({symbol for symbol, _ in key}) == len(key)
        if key not in self.index:
            self.index[key] = len(self.nodes)
            self.nodes.append(key)
        return self.index[key]

    def singleton(self, word):
        node = 1
        for symbol in reversed(word):
            node = self.node(((symbol, node),))
        return node

    @lru_cache(None)
    def union(self, a, b):
        if not a:
            return b
        if not b or a == b:
            return a
        assert a != 1 and b != 1
        aa, bb = dict(self.nodes[a]), dict(self.nodes[b])
        return self.node((x, self.union(aa.get(x, 0), bb.get(x, 0)))
                         for x in aa.keys() | bb.keys())

    @lru_cache(None)
    def difference(self, a, b):
        if not a or a == b:
            return 0
        if not b:
            return a
        assert a != 1 and b != 1
        bb = dict(self.nodes[b])
        return self.node((x, self.difference(child, bb.get(x, 0)))
                         for x, child in self.nodes[a])

    @lru_cache(None)
    def count(self, root):
        return 1 if root == 1 else sum(self.count(child) for _, child in self.nodes[root])

    def reachable(self, roots):
        seen = {0, 1}
        def visit(node):
            if node in seen:
                return
            seen.add(node)
            for _, child in self.nodes[node]:
                visit(child)
        for root in roots:
            visit(root)
        return sorted(seen)

    def size(self, root):
        return len(self.reachable((root,)))-1

    def contains(self, root, word):
        for symbol in word:
            root = dict(self.nodes[root]).get(symbol, 0)
            if not root:
                return False
        return root == 1

    def least_word(self, root):
        assert root
        word = []
        while root != 1:
            symbol, root = self.nodes[root][0]
            word.append(symbol)
        return word

    @lru_cache(None)
    def preimage(self, root):
        """Necessary prefix relation; every final carry state is allowed."""
        @lru_cache(None)
        def subset(states):
            if any(node == 1 for _, node in states):
                return 1
            choices = defaultdict(set)
            for state, node in states:
                for output, child in self.nodes[node]:
                    for symbol, target in inverse_edges(self.base, state, output):
                        choices[symbol].add((target, child))
            return self.node((symbol, subset(tuple(sorted(targets))))
                             for symbol, targets in choices.items())
        return subset(tuple((state, root) for state in ROOTS))

    @lru_cache(None)
    def finite_preimage(self, root, source_width):
        """Exact Q preimage of a full finite radial language."""
        base = self.base
        @lru_cache(None)
        def subset(states, pairs_left):
            if pairs_left == 0:
                if source_width % 2:
                    centers = set()
                    for (a, d, e, f, pending), node in states:
                        outputs = dict(self.nodes[node])
                        for x in range(base):
                            dd, first = divmod(2*x+a, base)
                            ff, low = divmod(2*first+e, base)
                            if (dd, ff) == (d, f) and outputs.get(low+pending) == 1:
                                centers.add(x)
                    return self.node((x, 1) for x in centers)
                return int(any(a == d and e == f and dict(self.nodes[node]).get(pending) == 1
                               for (a, d, e, f, pending), node in states))
            choices = defaultdict(set)
            for state, node in states:
                for output, child in self.nodes[node]:
                    for symbol, target in inverse_edges(base, state, output):
                        choices[symbol].add((target, child))
            return self.node((symbol, subset(tuple(sorted(targets)), pairs_left-1))
                             for symbol, targets in choices.items())
        return subset(tuple((state, root) for state in ROOTS), source_width//2)

    def export(self, roots):
        kept = self.reachable(roots)
        mapping = {old: new for new, old in enumerate(kept)}
        return [[(symbol, mapping[child]) for symbol, child in self.nodes[old]] for old in kept], mapping


def analyze(base):
    pattern = tuple(row['input_symbol'] for row in root_cycle(base))
    dag = LanguageDAG(base)
    stationary = dag.singleton(pattern)
    levels, basin, entries = [stationary], stationary, []
    while levels[-1]:
        preimage = dag.preimage(levels[-1])
        entries.append(dag.contains(preimage, pattern))
        following = dag.difference(preimage, stationary)
        levels.append(following)
        basin = dag.union(basin, following)
        assert len(levels) <= 2*len(pattern), 'no strict stripping descent established'
    assert entries[0] and not any(entries[1:])
    assert dag.preimage(basin) == basin
    rank = len(levels)-2
    boundary, language = [], basin
    for width in range(2*len(pattern)-1, -1, -1):
        language = dag.finite_preimage(language, width)
        boundary.append((width, language))
        if not language:
            break
    assert boundary[-1][1] == 0
    threshold = boundary[-1][0]+1
    assert rank < threshold and threshold >= 2*len(pattern)-1
    nodes, index = dag.export(levels+[basin]+[node for _, node in boundary])
    return {'base': base, 'stationary_pattern': pattern, 'pair_count': len(pattern),
        'nodes': nodes, 'avoiding_roots': [index[node] for node in levels],
        'avoiding_counts': [dag.count(node) for node in levels],
        'stationary_in_preimage': entries, 'maximum_entry_delay': rank,
        'basin_root': index[basin], 'basin_word_count': dag.count(basin),
        'basin_node_count': dag.size(basin),
        'boundary': [{'source_width': width, 'root': index[node],
                      'radial_source_count': dag.count(node)} for width, node in boundary],
        'minimum_initial_width_for_positive_depth': threshold,
        'minimum_width_decrease_per_stripping': 2*len(pattern)-rank,
        'all_finite_width_S_growth_cycles_excluded': True,
        'exact_finite_boundary_language': True, 'unclosed_prefix_paths_asserted_realizable': False}


def depth_bound(base, width):
    if base not in BASES or type(base) is not int:
        raise ValueError('a certified critical odd base is required')
    if type(width) is not int or width < 0:
        raise ValueError('a nonnegative retained width is required')
    length = len(root_cycle(base))
    threshold, delay = (71, 6) if base == 51 else (2*length, 2)
    return max(0, 1+(width-threshold)//(2*length-delay))


def counterexample():
    pattern = [row['input_symbol'] for row in root_cycle(51)]
    source_pairs = [23,55,15,69,63,74,53,0,8,71,14,19,55,6,63,63,65,63,
                    72,61,58,75,2,8,55,51,60,74,58,18,17,8,63,70,7]
    center, width, base = 21, 71, 51
    value = center*base**35
    for i, symbol in enumerate(source_pairs):
        low = min(symbol, base-1)
        value += low*base**i+(symbol-low)*base**(width-1-i)
    states = [(value, width)]
    for _ in range(6):
        states.append(q_step(*states[-1], base))
        assert states[-1] is not None
    prefixes = [radial_prefix(value, width, base, min(36, width//2)) for value, width in states]
    assert prefixes[-1] == pattern and all(prefix != pattern for prefix in prefixes[:-1])
    return {'base': base, 'source_pairs': source_pairs, 'source_center_digit': center,
        'states': states, 'radial_prefixes': prefixes, 'successful_maps_to_first_S': 6,
        'source_width': 71, 'target_S_depth': 1,
        'old_seventy_two_digits_per_block_bound_is_false': True,
        'infinite_survival_asserted': False}


def failed_short_survival_cutoff():
    state, elapsed = (8, 1), 0
    while True:
        following = q_step(*state, 51)
        if following is None:
            break
        state = following
        elapsed += 1
    assert elapsed == 216
    return {'base': 51, 'source': [8, 1], 'successful_maps': elapsed,
            'failure_state': state, 'one_hundred_map_termination_cutoff_is_false': True}


def build_certificate():
    return {'schema': 'critical-odd-growth-v1', 'bases': [analyze(base) for base in BASES],
        'base51_counterexample': counterexample(),
        'failed_short_survival_cutoff': failed_short_survival_cutoff(),
        'depth_theorem': 'S-depth k>=1 implies n>=K+(2L-R)*(k-1)',
        'mixed_block_count_growth_cycles_excluded': True,
        'arbitrary_Q_orbit_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'all_critical_odd_bases_without_base_bound_asserted': False,
        'finite_prefix_paths_used_as_actual_orbits': False}
