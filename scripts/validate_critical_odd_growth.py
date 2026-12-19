"""Rebuild complete critical odd prefix languages with forward columns.

This checker imports no producer arithmetic or language implementation.
Central closures use direct digit equations; a literal digit-array replay
checks the base51 counterexample independently of integer reversal.
"""
from collections import defaultdict
from functools import lru_cache
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/rigidity_checkpoint_verification.json'
CHECKPOINT_SHA = '7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273'
BASES = (51, 65, 75, 113, 141, 147, 173, 185)
ROOTS = ((0,0,1,0,0), (0,0,1,1,1))
BOUND_FILES = {CHECKPOINT, 'docs/critical-odd-growth.md', 'lychrelf/critical_odd_growth.py',
    'scripts/certify_critical_odd_growth.py', 'scripts/validate_critical_odd_growth.py',
    'tests/test_critical_odd_growth.py', 'docs/auxiliary-stationary-rays.md',
    'docs/odd-auxiliary-growth.md', 'docs/five-critical-growth.md',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/odd_auxiliary_growth.py',
    'results/odd_auxiliary_growth.json.gz', 'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py'}


@lru_cache(None)
def forward(base, state):
    c, d, e, f, pending = state
    records = []
    for symbol in range(2*base-1):
        cc, low_first = divmod(symbol+c, base)
        for dd in (0, 1):
            high_first = symbol+dd-base*d
            if not 0 <= high_first < base:
                continue
            ee, low_second = divmod(low_first+high_first+e, base)
            for ff in (0, 1):
                high_second = low_first+high_first+ff-base*f
                if 0 <= high_second < base:
                    records.append((symbol, low_second+pending, (cc,dd,ee,ff,high_second)))
    return tuple(records)


class AuditLanguages:
    def __init__(self, base):
        self.base = base
        self.table = [(), ()]
        self.unique = {}

    def intern(self, transitions):
        key = tuple(sorted((x, child) for x, child in transitions if child))
        if not key:
            return 0
        assert len(key) == len(dict(key))
        if key not in self.unique:
            self.unique[key] = len(self.table)
            self.table.append(key)
        return self.unique[key]

    def singleton(self, word):
        root = 1
        for x in reversed(word):
            root = self.intern(((x, root),))
        return root

    @lru_cache(None)
    def subtract(self, left, right):
        if left == right or left == 0:
            return 0
        if right == 0:
            return left
        assert left > 1 and right > 1
        target = dict(self.table[right])
        return self.intern((x, self.subtract(child, target.get(x, 0))) for x, child in self.table[left])

    @lru_cache(None)
    def join(self, left, right):
        if left == 0:
            return right
        if right == 0 or left == right:
            return left
        assert left > 1 and right > 1
        a, b = dict(self.table[left]), dict(self.table[right])
        return self.intern((x, self.join(a.get(x, 0), b.get(x, 0))) for x in a.keys() | b.keys())

    @lru_cache(None)
    def cardinality(self, root):
        return int(root == 1) if root < 2 else sum(self.cardinality(child) for _, child in self.table[root])

    def node_count(self, root):
        pending, seen = [root], set()
        while pending:
            node = pending.pop()
            if node in seen:
                continue
            seen.add(node)
            pending.extend(child for _, child in self.table[node])
        return len(seen)

    def accepts(self, root, word):
        for x in word:
            root = dict(self.table[root]).get(x, 0)
        return root == 1

    def import_nodes(self, saved):
        assert saved[:2] == [[], []]
        translated, lengths, seen = [0, 1], [None, 0], set()
        for index, edges in enumerate(saved[2:], 2):
            pairs = [tuple(edge) for edge in edges]
            assert pairs and pairs == sorted(pairs) and len(pairs) == len(dict(pairs))
            assert all(type(x) is int and 0 <= x <= 2*self.base-2 and
                       type(child) is int and 0 < child < index for x, child in pairs)
            assert len({lengths[child] for _, child in pairs}) == 1
            key = tuple(pairs)
            assert key not in seen
            seen.add(key)
            translated.append(self.intern((x, translated[child]) for x, child in pairs))
            lengths.append(1+lengths[pairs[0][1]])
        return translated, lengths

    @lru_cache(None)
    def predecessor(self, root, source_width=None):
        @lru_cache(None)
        def convert(nfa_states, remaining):
            if remaining == 0:
                if source_width is None:
                    return int(any(node == 1 for _, node in nfa_states))
                if source_width % 2 == 0:
                    for (c,d,e,f,p), node in nfa_states:
                        if c == d and e == f and self.accepts(node, (p,)):
                            return 1
                    return 0
                accepted = set()
                for (c,d,e,f,p), node in nfa_states:
                    for middle in range(self.base):
                        first = 2*middle+c-self.base*d
                        low = 2*first+e-self.base*f
                        if 0 <= first < self.base and 0 <= low < self.base and self.accepts(node, (low+p,)):
                            accepted.add(middle)
                return self.intern((middle, 1) for middle in accepted)
            outgoing = defaultdict(set)
            for carry, node in nfa_states:
                labels = dict(self.table[node])
                for symbol, output, target in forward(self.base, carry):
                    if output in labels:
                        outgoing[symbol].add((target, labels[output]))
            return self.intern((symbol, convert(tuple(sorted(targets)), remaining-1))
                               for symbol, targets in outgoing.items())
        if source_width is None:
            depth, node = 0, root
            while node > 1:
                node = self.table[node][0][1]
                depth += 1
            if root == 0:
                return 0
        else:
            depth = source_width//2
        return convert(tuple((state, root) for state in ROOTS), depth)


def frozen_patterns():
    data = json.loads(gzip.decompress((ROOT/'results/odd_auxiliary_growth.json.gz').read_bytes()))
    return {row['base']: row['pattern'] for row in data['bases']}


def verify_base(row, patterns=None):
    base = row['base']
    assert base in BASES
    pattern = row['stationary_pattern']
    if patterns is None:
        patterns = frozen_patterns()
    assert pattern == patterns[base]
    length = len(pattern)
    assert row['pair_count'] == length
    audit = AuditLanguages(base)
    ids, lengths = audit.import_nodes(row['nodes'])
    roots = row['avoiding_roots']
    assert 3 <= len(roots) <= 2*length
    assert all(type(i) is int and 0 <= i < len(ids) for i in roots)
    assert all(i == 0 or lengths[i] == length for i in roots)
    stationary = audit.singleton(pattern)
    assert ids[roots[0]] == stationary and roots[-1] == 0
    assert all(root != 0 for root in roots[:-1])
    flags, basin = [], 0
    for i, root in enumerate(roots):
        actual = ids[root]
        assert row['avoiding_counts'][i] == audit.cardinality(actual)
        basin = audit.join(basin, actual)
        if i+1 < len(roots):
            preimage = audit.predecessor(actual)
            flags.append(audit.accepts(preimage, pattern))
            assert audit.subtract(preimage, stationary) == ids[roots[i+1]]
    assert len(row['avoiding_counts']) == len(roots)
    assert flags == row['stationary_in_preimage'] and flags[0] and not any(flags[1:])
    delay = len(roots)-2
    assert row['maximum_entry_delay'] == delay == (6 if base == 51 else 2)
    assert 0 <= row['basin_root'] < len(ids) and basin == ids[row['basin_root']]
    assert audit.predecessor(basin) == basin
    assert row['basin_word_count'] == audit.cardinality(basin)
    assert row['basin_node_count'] == audit.node_count(basin)
    boundary = row['boundary']
    assert len(boundary) == (2 if base == 51 else 1)
    width, current = 2*length, basin
    for entry in boundary:
        width -= 1
        assert entry['source_width'] == width
        root = entry['root']
        assert type(root) is int and 0 <= root < len(ids)
        current = audit.predecessor(current, width)
        assert current == ids[root]
        assert entry['radial_source_count'] == audit.cardinality(current)
    assert current == 0
    threshold = width+1
    assert threshold == (71 if base == 51 else 2*length)
    assert row['minimum_initial_width_for_positive_depth'] == threshold > delay
    assert row['minimum_width_decrease_per_stripping'] == 2*length-delay > 0
    assert row['all_finite_width_S_growth_cycles_excluded'] is True
    assert row['exact_finite_boundary_language'] is True
    assert row['unclosed_prefix_paths_asserted_realizable'] is False
    return {'base': base, 'pair_count': length, 'maximum_entry_delay': delay,
        'minimum_initial_width_for_positive_depth': threshold,
        'minimum_width_decrease_per_stripping': 2*length-delay,
        'complete_basin_word_count': row['basin_word_count'],
        'complete_basin_node_count': row['basin_node_count'],
        'certificate_nodes': len(row['nodes']),
        'boundary_source_counts': [entry['radial_source_count'] for entry in boundary]}


def literal_q(word, base):
    carry, first = 0, []
    for low, high in zip(word, reversed(word)):
        carry, digit = divmod(low+high+carry, base)
        first.append(digit)
    if carry:
        return None
    carry, result = 1, []
    for low, high in zip(first, reversed(first)):
        carry, digit = divmod(low+high+carry, base)
        result.append(digit)
    return result+[carry]


def value(word, base):
    result = 0
    for digit in reversed(word):
        result = result*base+digit
    return result


def verify_counterexample(row):
    assert row['base'] == 51 and row['source_width'] == 71
    pairs, middle = row['source_pairs'], row['source_center_digit']
    assert len(pairs) == 35 and 0 <= middle < 51
    low = [min(x, 50) for x in pairs]
    high = [x-y for x, y in zip(pairs, low)]
    word = low+[middle]+list(reversed(high))
    assert all(0 <= x < 51 for x in word)
    states, prefixes = [], []
    for t in range(7):
        states.append([value(word, 51), len(word)])
        prefixes.append([word[i]+word[-1-i] for i in range(min(36, len(word)//2))])
        if t != 6:
            word = literal_q(word, 51)
            assert word is not None
    assert row['states'] == states and row['radial_prefixes'] == prefixes
    pattern = frozen_patterns()[51]
    assert prefixes[-1] == pattern and all(prefix != pattern for prefix in prefixes[:-1])
    assert row['successful_maps_to_first_S'] == 6 and row['target_S_depth'] == 1
    assert row['old_seventy_two_digits_per_block_bound_is_false'] is True
    assert row['infinite_survival_asserted'] is False


def verify_failed_cutoff(row):
    assert row['base'] == 51 and row['source'] == [8, 1]
    assert row['successful_maps'] == 216
    word = [8]
    for _ in range(216):
        word = literal_q(word, 51)
        assert word is not None
    assert literal_q(word, 51) is None
    assert row['failure_state'] == [value(word, 51), len(word)]
    assert row['one_hundred_map_termination_cutoff_is_false'] is True


def check_scope(data):
    assert data['schema'] == 'critical-odd-growth-v1'
    assert [row['base'] for row in data['bases']] == list(BASES)
    assert data['depth_theorem'] == 'S-depth k>=1 implies n>=K+(2L-R)*(k-1)'
    assert data['mixed_block_count_growth_cycles_excluded'] is True
    for key in ('arbitrary_Q_orbit_termination_asserted', 'ordinary_lychrel_existence_asserted',
                'all_critical_odd_bases_without_base_bound_asserted', 'finite_prefix_paths_used_as_actual_orbits'):
        assert data[key] is False


def validate(data, hashes=True):
    check_scope(data)
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1248
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    patterns = frozen_patterns()
    rows = [verify_base(row, patterns) for row in data['bases']]
    verify_counterexample(data['base51_counterexample'])
    verify_failed_cutoff(data['failed_short_survival_cutoff'])
    return {'status': 'critical_odd_growth_independently_verified',
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 1248, 'imports_producer_arithmetic': False,
        'bases': rows, 'certificate_node_count': sum(row['certificate_nodes'] for row in rows),
        'complete_symbolic_preimage_languages_rebuilt': True,
        'exact_finite_central_closures_rebuilt': True,
        'literal_base51_depth_counterexample_replayed': True,
        'failed_one_hundred_map_short_seed_cutoff_replayed': True,
        'all_listed_bases_all_finite_width_S_growth_cycles_excluded': True,
        'mixed_block_count_growth_cycles_excluded': True,
        'all_width_induction_is_written_mathematics_not_proof_assistant_formalization': True,
        'arbitrary_Q_orbit_termination_asserted': False,
        'ordinary_lychrel_existence_asserted': False,
        'all_critical_odd_bases_without_base_bound_asserted': False}


def main():
    name = 'results/critical_odd_growth_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/critical_odd_growth_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
