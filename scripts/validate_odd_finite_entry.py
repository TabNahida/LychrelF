"""Independently reconstruct exact prefix basins and odd finite boundaries."""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, root_cycle
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_critical_odd_growth import AuditLanguages
from scripts.validate_odd_repeated_preimage_strips import raw_edges

CHECKPOINT = 'results/ancestry_checkpoint_verification.json'
CHECKPOINT_SHA = '0d8aa378323b3cd5f47762c8a2a0854c0653da2178a663cf9d7feb7c6ea40aed'
CERTIFICATE = 'results/odd_finite_entry_certificate.json.gz'
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
BOUND_FILES = {CHECKPOINT,
    'docs/odd-finite-entry.md', 'lychrelf/odd_finite_entry.py',
    'scripts/certify_odd_finite_entry.py', 'scripts/validate_odd_finite_entry.py',
    'tests/test_odd_finite_entry.py',
    'docs/odd-pulse-double-preimages.md', 'docs/odd-rigid-depth-pulses.md',
    'docs/odd-depth-transfer-invariants.md', 'docs/auxiliary-stationary-rays.md',
    'docs/critical-odd-growth.md', 'docs/odd-stationary-preimages.md',
    'lychrelf/auxiliary_stationary_rays.py', 'lychrelf/critical_odd_growth.py',
    'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/odd_rigid_depth_pulses.py',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_odd_repeated_preimage_strips.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py'}


class CenterAudit(AuditLanguages):
    """Frozen independent DAG operations, with independent inverse columns."""
    @lru_cache(None)
    def pullback(self, language, source_width=None):
        if not language:
            return 0
        if source_width is None:
            remaining, node = 0, language
            while node > 1:
                remaining += 1
                node = self.table[node][0][1]
        else:
            remaining = source_width//2

        @lru_cache(None)
        def walk(states, pairs):
            if pairs == 0:
                if source_width is None:
                    return int(any(node == 1 for _, node in states))
                if source_width % 2 == 0:
                    return int(any(a == d and e == f and self.accepts(node, (p,))
                                   for (a, d, e, f, p), node in states))
                centers = set()
                for (a, d, e, f, p), node in states:
                    for z in range(self.base):
                        u = 2*z+a-self.base*d
                        low = 2*u+e-self.base*f
                        if 0 <= u < self.base and 0 <= low < self.base and self.accepts(node, (low+p,)):
                            centers.add(z)
                return self.intern((z, 1) for z in centers)
            transitions = defaultdict(set)
            for state, node in states:
                for output, child in self.table[node]:
                    for symbol, target in raw_edges(self.base, state, output):
                        transitions[symbol].add((target, child))
            return self.intern((x, walk(tuple(sorted(targets)), pairs-1))
                               for x, targets in transitions.items())

        return walk(tuple((state, language) for state in ROOTS), remaining)


def clear_audit_caches():
    for name in ('subtract', 'join', 'cardinality', 'predecessor'):
        getattr(AuditLanguages, name).cache_clear()
    CenterAudit.pullback.cache_clear()
    raw_edges.cache_clear()


def verify_symbolic(saved):
    assert saved['coefficient_variables'] == ['b', 'z', '1']
    assert saved['base_scope'] == 'every integer b>=2'
    assert saved['assumed_digit_bounds'] == '0<=z,u,low<b and 0<=p<b'
    assert saved['finite_sampling_used_as_proof'] is False
    assert len(saved['carry_cases']) == 16
    for row, flags in zip(saved['carry_cases'], product((0, 1), repeat=4)):
        a, d, e, f = flags
        assert row['source_flags'] == list(flags)
        A, D, E, F = row['target_flags']
        assert (A, D, E, F) == (d, a, f, e)
        x = row['input_pair_coefficients']
        assert x == [0, 2, 0]
        # Substitute the reflected carry choices separately in both columns.
        u = [x[0]-A, x[1], x[2]+a]
        v = [x[0]-d, x[1], x[2]+D]
        assert u == v == row['first_digit_coefficients'] == [-d, 2, a]
        low = [u[0]+v[0]-E, u[1]+v[1], u[2]+v[2]+e]
        high = [u[0]+v[0]-f, u[1]+v[1], u[2]+v[2]+F]
        assert low == high == row['second_digit_coefficients'] == [-2*d-f, 4, 2*a+e]
    assert saved['precenter_reference_first_carries'] == [1, 0]
    assert saved['reflected_terminal_first_carries'] == [0, 1]
    assert saved['rigid_terminal_first_carries'] == [0, 0]
    assert saved['reflected_terminal_first_carries'] != saved['rigid_terminal_first_carries']


def verify_local(saved):
    base = saved['base']
    records = []
    for a, d, e, f in product((0, 1), repeat=4):
        for p, z in product(range(base), repeat=2):
            u = 2*z+a-base*d
            low = 2*u+e-base*f
            if not (0 <= u < base and 0 <= low < base):
                continue
            state, target = (a, d, e, f, p), (d, a, f, e, low)
            assert (2*z, target) in raw_edges(base, state, low+p)
            records.append((state, z, (2*z, low+p, target)))
    assert saved['attempted_centers'] == 16*base*base
    assert saved['legal_centers'] == len(records)
    assert saved['canonical_embedding_digest'] == sha256(json.dumps(records, separators=(',', ':')).encode()).hexdigest()
    raw_edges.cache_clear()
    return len(records)


def verify_control(saved):
    base = saved['base']
    assert type(base) is int and base > 5 and base % 4 == 1 and positive_odd_base(base)
    reference = root_cycle(base)
    pattern = [row['input_symbol'] for row in reference]
    length, audit = len(pattern), CenterAudit(base)
    assert saved['pair_count'] == length >= 2
    assert saved['stationary_pattern'] == pattern
    assert saved['critical_sites'] == [i for i, row in enumerate(reference) if row['second_sum'] == base-1]
    assert saved['precenter_reference_state'] == list(reference[-1]['state']) == [1, 0, 0, 1, base//2]
    assert saved['terminal_reference_state'] == list(reference[-1]['target_state']) == [0, 0, 1, 1, 1]
    assert saved['language_names'] == ['S', 'Pre(S)', 'H=Pre^2(S)', 'Pre(H)', 'finite_boundary', 'A1', 'A2']
    translated, lengths = audit.import_nodes(saved['nodes'])
    roots = saved['language_roots']
    assert len(roots) == 7
    assert all(type(root) is int and 0 <= root < len(translated) for root in roots)
    assert all(root == 0 or lengths[root] == length for root in roots)
    stationary = audit.singleton(pattern)
    first = audit.pullback(stationary)
    basin = audit.pullback(first)
    closed = audit.pullback(basin)
    boundary = audit.pullback(basin, 2*length-1)
    a1 = audit.subtract(first, stationary)
    a2 = audit.subtract(audit.pullback(a1), stationary)
    rebuilt = [stationary, first, basin, closed, boundary, a1, a2]
    assert [translated[root] for root in roots] == rebuilt
    assert closed == basin and boundary == 0
    assert audit.subtract(first, basin) == 0
    assert audit.pullback(a2) == 0
    assert not audit.accepts(audit.pullback(a1), pattern)
    assert saved['language_word_counts'] == [audit.cardinality(node) for node in rebuilt]
    assert saved['maximum_entry_delay'] == (2 if a2 else 1)
    assert saved['finite_boundary_source_width'] == 2*length-1
    assert saved['minimum_initial_width_for_positive_depth'] == 2*length
    assert saved['uniform_width_decrease'] == 2*length-2
    kept, pending = {0, 1}, list(roots)
    while pending:
        node = pending.pop()
        if node in kept:
            continue
        kept.add(node)
        pending.extend(child for _, child in saved['nodes'][node])
    assert kept == set(range(len(saved['nodes'])))
    clear_audit_caches()
    return len(saved['nodes'])


def verify_parity_witness(saved):
    assert saved['base'] == 173 and saved['selected_critical_phases'] == [54]
    base, reference = 173, root_cycle(173)
    stationary = [row['input_symbol'] for row in reference]
    pulse = stationary[:]
    assert reference[54]['second_sum'] == base-1
    sign = 2*reference[54]['state'][0]-1
    for phase in (53, 54):
        pulse[phase] += sign*(base//2)
    assert saved['stationary_word'] == stationary
    assert saved['intermediate_word'] == pulse
    word = saved['source_word']
    carries = list(map(tuple, saved['source_carries']))
    assert len(word) == len(stationary) and len(carries) == len(word)+1
    assert carries[0] in ROOTS
    for phase, (symbol, output) in enumerate(zip(word, pulse)):
        assert (symbol, carries[phase+1]) in raw_edges(base, carries[phase], output)
    states = set(ROOTS)
    for symbol, output in zip(pulse, stationary):
        states = {target for state in states for x, target in raw_edges(base, state, output) if x == symbol}
        assert states
    assert sum(word) % 2 == saved['source_digit_sum_parity'] == 1
    assert saved['necessary_prefix_chain'] is True and saved['actual_finite_center_asserted'] is False
    raw_edges.cache_clear()


def verify(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3292
        assert set(data['source_hashes']) == BOUND_FILES
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data['schema'] == 'odd-finite-entry-v1'
    assert data['base_class'] == 'stationary-positive b=1 mod4 above5'
    assert data['exact_width_2L_minus_1_basin_preimage_empty'] is True
    assert data['uniform_maximum_entry_delay'] == 2
    assert data['minimum_initial_width_for_positive_depth'] == '2L'
    assert data['depth_bound'] == 'max(0,1+floor((n-2L)/(2L-2)))'
    assert data['all_defined_times_including_zero'] is True
    assert data['mixed_stationary_growth_cycles_excluded'] is True
    assert data['arbitrary_Q_termination_asserted'] is False
    assert data['ordinary_lychrel_existence_asserted'] is False
    assert data['necessary_prefix_paths_asserted_realizable'] is False
    verify_symbolic(data['center_embedding'])
    verify_parity_witness(data['odd_basin_parity_witness'])
    assert [row['base'] for row in data['local_controls']] == list(range(2, 14))
    local_count = sum(verify_local(row) for row in data['local_controls'])
    bases = [base for base in range(9, 2002, 4) if positive_odd_base(base)]
    assert [row['base'] for row in data['controls']] == bases
    nodes = sum(verify_control(row) for row in data['controls'])
    return {'status': 'odd_finite_entry_independently_verified',
            'control_bases': len(bases), 'critical_control_bases': sum(bool(row['critical_sites']) for row in data['controls']),
            'exact_empty_finite_boundaries': len(bases), 'saved_language_nodes': nodes,
            'symbolic_center_embedding_cases': 16, 'exhaustive_local_legal_centers': local_count,
            'odd_basin_parity_counterexample_verified': True,
            'uniform_maximum_entry_delay': 2,
            'minimum_initial_width_for_positive_depth': '2L',
            'uniform_width_decrease': '2L-2',
            'mixed_stationary_growth_cycles_excluded': True,
            'arbitrary_Q_termination_asserted': False}


def main():
    sys.setrecursionlimit(30000)
    data = json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes()))
    report = verify(data) | {
        'certificate': CERTIFICATE, 'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
        'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
        'preserved_non_overview_bindings': 3292, 'source_hashes': data['source_hashes']}
    (ROOT/'results/odd_finite_entry_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__':
    main()
