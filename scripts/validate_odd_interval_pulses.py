"""Independent raw-column projection and unbounded affine pulse checks."""
from collections import defaultdict
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from scripts.validate_odd_stationary_preimages import positive, raw_reference
from scripts.validate_odd_repeated_preimage_strips import rebuild, raw_edges
from scripts.validate_critical_odd_growth import AuditLanguages
from scripts.validate_odd_noncritical_growth import plus, times, const, minus, digit, feasible, value
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/entry_checkpoint_verification.json'
CHECKPOINT_SHA = 'c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979'
CERTIFICATE = 'results/odd_interval_pulses_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'docs/odd-interval-pulses.md', 'lychrelf/odd_interval_pulses.py',
    'scripts/certify_odd_interval_pulses.py', 'scripts/validate_odd_interval_pulses.py',
    'tests/test_odd_interval_pulses.py', 'lychrelf/auxiliary_stationary_rays.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_live_preimage_strips.py',
    'lychrelf/odd_rigid_depth_pulses.py', 'lychrelf/odd_noncritical_growth.py',
    'lychrelf/odd_repeated_preimage_strips.py',
    'scripts/validate_odd_stationary_preimages.py', 'scripts/validate_odd_repeated_preimage_strips.py',
    'scripts/validate_critical_odd_growth.py', 'scripts/validate_odd_noncritical_growth.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/odd-stationary-preimages.md', 'docs/odd-repeated-preimage-strips.md',
    'docs/odd-live-preimage-strips.md', 'docs/odd-rigid-depth-pulses.md',
    'docs/auxiliary-stationary-rays.md'}


def eq(a, b): return [minus(a, b), minus(b, a)]


def verify_symbolic(data):
    assert data['parameter_scope'] == 'all integers m>=4 and unrestricted integer k'
    assert data['finite_sampling_used_as_proof'] is False
    expected_modes, expected_construct, violations = [], [], 0
    for mode in ('U', 'N', 'P', 'T'):
        for c, d, dd, bit in product((0, 1), repeat=4):
            if mode == 'N' and c == d or mode in ('P', 'T') and c != d: continue
            h = 0 if mode == 'U' else 1-2*c if mode == 'T' else 2*c-1
            hh = bit+d-1-h
            if hh not in (-1, 0, 1): continue
            m, b, _, r, rr, constraints = raw_reference((0, c, d, dd))
            # The frozen reference uses m=2t. Substitute t=m/2 exactly.
            def convert(row):
                assert row[0] % 2 == 0
                return (row[0]//2, row[1], row[2])
            m, b, r, rr = map(convert, (m, b, r, rr))
            constraints = [convert(row) for row in constraints]+[plus(m, const(-4))]
            if mode == 'P': constraints += eq(r, m)
            if mode == 'T': constraints += eq(r, times(2*c, m))
            constraints += digit(plus(r, times(h, m)), b)+digit(plus(rr, times(hh, m)), b)
            target = 'U' if hh == 0 else 'N' if d != dd else 'T' if mode == 'P' else 'P'
            errors = []
            if target == 'P': errors.append(minus(rr, m))
            extra = []
            if mode == 'P':
                errors.append(minus(rr, times(2*c, m)))
                if dd != c: extra.append([])
            if mode == 'T' and target != 'N': extra.append([])
            extra += [[plus(times(sign, error), const(-1))] for error in errors for sign in (-1, 1)]
            row = data['mode_cases'][len(expected_modes)]
            assert row['id'] == [mode, c, d, dd, bit] and row['target_mode'] == target
            assert (feasible(constraints) is None) == (row['witness'] is None)
            if row['witness'] is not None: assert all(value(item, *row['witness']) >= 0 for item in constraints)
            for extra_rows in extra: assert feasible(constraints+extra_rows) is None
            assert row['excluded_systems'] == len(extra)
            violations += len(extra)
            expected_modes.append(row['id'])
    m, z = (1, 0, 0), (0, 1, 0)
    b = plus(times(2, m), const(1))
    for region in ('interior', 'zero', 'maximum'):
        for parity, a, d, e, f, F in product((0, 1), repeat=6):
            if region != 'interior' and (parity or (e, f, F) != ((1, 1, 1) if region == 'zero' else (0, 0, 0))): continue
            rho = plus(times(2, z), const(parity)) if region == 'interior' else const(0) if region == 'zero' else times(2, m)
            D = a ^ parity
            twice_u = plus(rho, const(a-D), times(2*f, m))
            twice_v = plus(rho, const(-a+D), times(2*f, m))
            assert all(n % 2 == 0 for n in twice_u+twice_v)
            u, v = (tuple(n//2 for n in expr) for expr in (twice_u, twice_v))
            x = plus(u, const(-a), times(d, b))
            low, pending = plus(u, v, const(e), times(-f, b)), plus(u, v, const(F), times(-f, b))
            constraints = [plus(m, const(-4))]
            if region == 'interior': constraints += [plus(rho, const(-1)), minus(plus(times(2, m), const(-1)), rho)]
            obligations = [x, minus(times(4, m), x)]
            for expr in (u, v, low, pending): obligations += digit(expr, b)
            row = data['construction_cases'][len(expected_construct)]
            assert row['id'] == [region, parity, a, d, e, f, F]
            assert (feasible(constraints) is None) == (row['witness'] is None)
            if row['witness'] is not None: assert all(value(item, *row['witness']) >= 0 for item in constraints)
            for item in obligations: assert feasible(constraints+[plus(times(-1, item), const(-1))]) is None
            assert row['excluded_systems'] == len(obligations)
            violations += len(obligations)
            expected_construct.append(row['id'])
    assert len(data['mode_cases']) == len(expected_modes) == 32
    assert len(data['construction_cases']) == len(expected_construct) == 72
    assert data['excluded_unbounded_systems'] == violations == 758
    return violations


def verify_control(data):
    base = data['base']
    assert type(base) is int and base > 5 and base % 2 and positive(base)
    walk, m = root_cycle(base), base//2
    length = len(walk)
    odd, nu = base+5, 0
    while odd % 2 == 0: odd //= 2; nu += 1
    sites = [(i, 2*row['state'][0]-1) for i, row in enumerate(walk) if row['second_sum'] == base-1]
    assert data['pair_count'] == length and data['valuation_b_plus_5'] == nu
    assert data['odd_part_b_plus_5'] == odd and data['critical_sites'] == [list(item) for item in sites]
    for phase, sign in sites:
        assert odd >= 5 and odd % 3 != 0
        start = phase
        while start and walk[start-1]['state'][0] != walk[start-1]['state'][1]: start -= 1
        assert start == phase-nu+1 and phase-nu >= 0
        previous = walk[phase-nu]['state']
        assert previous[0] == previous[1] and previous[4] not in (0, 2*m, m)
    expected_choices = list(product(range(nu+1), repeat=len(sites)))
    assert len(data['patterns']) == len(expected_choices) == (nu+1)**len(sites)
    languages = AuditLanguages(base)
    expected = 0
    for pattern, choices in zip(data['patterns'], expected_choices):
        assert pattern['interval_lengths'] == list(choices)
        heights = [0]*(length+1)
        for (phase, sign), size in zip(sites, choices):
            for j in range(size): heights[phase-j] = sign if j % 2 == 0 else -sign
        assert pattern['heights'] == heights
        word = [row['input_symbol']+m*(heights[i]+heights[i+1]) for i, row in enumerate(walk)]
        assert pattern['intermediate_word'] == word
        bits = [heights[i]+heights[i+1]-row['state'][1]+1 for i, row in enumerate(walk)]
        assert set(bits) <= {0, 1}
        for phase, sign in sites:
            left, middle, right = bits[phase-1:phase+2]
            assert (not middle or left and right) if sign == -1 else (middle or not left and not right)
        path = pattern['predecessor_carries']
        assert len(path) == length+1 and tuple(path[0]) in ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))
        assert len(pattern['predecessor_word']) == length
        for i, x in enumerate(pattern['predecessor_word']):
            assert (x, tuple(path[i+1])) in raw_edges(base, tuple(path[i]), word[i])
        expected = languages.join(expected, languages.singleton(word))
    graph = rebuild(base, False)
    accepted = set(graph['accepting'])
    roots = [int(i in accepted) for i in range(len(graph['layers'][-1]))]
    for phase in range(length-1, -1, -1):
        outputs = [defaultdict(int) for _ in graph['layers'][phase]]
        ref = walk[phase]
        for source, _, bit, target in graph['edges'][phase]:
            y = ref['input_symbol']+m*(bit+ref['state'][1]-1)
            outputs[source][y] = languages.join(outputs[source][y], roots[target])
        roots = [languages.intern(row.items()) for row in outputs]
    actual = 0
    for root in roots: actual = languages.join(actual, root)
    translated, lengths = languages.import_nodes(data['projected_nodes'])
    assert translated[data['projected_root']] == actual == expected
    assert lengths[data['projected_root']] == length
    kept, pending = {0, 1}, [data['projected_root']]
    while pending:
        node = pending.pop()
        if node in kept: continue
        kept.add(node)
        pending.extend(child for _, child in data['projected_nodes'][node])
    assert kept == set(range(len(data['projected_nodes'])))
    assert languages.cardinality(actual) == data['projected_word_count'] == (nu+1)**len(sites)
    count = len(data['patterns'])
    for name in ('join', 'subtract', 'cardinality', 'predecessor'): getattr(AuditLanguages, name).cache_clear()
    raw_edges.cache_clear()
    return count


def verify(data, bindings=True):
    assert data['schema'] == 'odd-interval-pulses-v1'
    assert data['base_scope'] == 'all stationary-positive odd b>5'
    assert data['projected_intermediate_cardinality'] == '(v2(b+5)+1)^q, q<=2'
    assert data['maximum_nonstationary_changed_positions'] == 4
    for flag in ('finite_center_realizability_asserted', 'uniform_temporal_entry_bound_asserted',
                 'arbitrary_Q_termination_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == 3350
    if bindings:
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3350
        assert set(data['source_hashes']) == BOUND_FILES
        for name, digest in data['source_hashes'].items(): assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    verify_symbolic(data['symbolic'])
    bases = [base for base in range(9, 2002, 2) if positive(base)]+[2555]
    assert [row['base'] for row in data['controls']] == bases
    total = sum(verify_control(row) for row in data['controls'])
    return {'status': 'odd_interval_pulses_independently_verified', 'control_bases': len(bases),
            'critical_control_bases': sum(bool(row['critical_sites']) for row in data['controls']),
            'projected_patterns_and_constructed_paths': total,
            'saved_projected_language_nodes': sum(len(row['projected_nodes']) for row in data['controls']),
            'unbounded_excluded_systems': 758, 'preserved_non_overview_bindings': 3350}


def main():
    sys.setrecursionlimit(30000)
    report = verify(json.loads(gzip.decompress((ROOT/CERTIFICATE).read_bytes())))
    report['certificate'] = CERTIFICATE
    report['certificate_sha256'] = sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest()
    report['source_hashes'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)}
    (ROOT/'results/odd_interval_pulses_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({key: value for key, value in report.items() if key != 'source_hashes'}))


if __name__ == '__main__': main()
