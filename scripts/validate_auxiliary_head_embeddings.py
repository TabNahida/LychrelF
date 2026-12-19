"""Independently check fixed-head columns, blocks, domains, and finite controls."""
from collections import deque
from fractions import Fraction
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/auxiliary_checkpoint_verification.json'
CHECKPOINT_SHA = '659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1'
BOUND_FILES = {CHECKPOINT, 'docs/auxiliary-head-embeddings.md',
    'lychrelf/auxiliary_head_embeddings.py', 'scripts/certify_auxiliary_head_embeddings.py',
    'scripts/validate_auxiliary_head_embeddings.py', 'tests/test_auxiliary_head_embeddings.py',
    'lychrelf/stationary_plateau_buffers.py', 'docs/stationary-arithmetic-classification.md',
    'docs/auxiliary-even-stationarity.md', 'docs/odd-core-descent.md',
    'results/odd_core_descent_validation.json',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py'}


def rev(value, width, base):
    out = 0
    for _ in range(width):
        out = base*out+value % base
        value //= base
    assert value == 0
    return out


def stationary_edges(base, state):
    c, d, e, f, k = state
    found = set()
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        symbol = base*(cc+d+ee)-c-dd-e-k
        u, v = symbol+c-base*cc, symbol+dd-base*d
        a, z = u+v+e-base*ee, u+v+ff-base*f
        if 0 <= symbol <= 2*base-2 and all(0 <= x < base for x in (u, v, a, z)):
            assert a+k == symbol
            found.add((symbol, (cc, dd, ee, ff, z)))
    return found


def verify_path(base, pattern, states):
    states = list(map(tuple, states))
    assert len(states) == len(pattern)+1
    assert states[0] in ((1, 0, 0, 0, 0), (1, 0, 0, 1, 1))
    assert states[-1] == (0, 0, 1, 1, 1)
    for source, target, symbol in zip(states, states[1:], pattern):
        assert (symbol, target) in stationary_edges(base, source)
    assert (pattern[-1], (0, 0, 1, 0, 0)) in stationary_edges(base, states[-2])


def constants(base, pattern):
    length, power = len(pattern), base**len(pattern)
    u, v = 1, 0
    for i, symbol in enumerate(pattern):
        u += symbol*base**i
        v = v*base+symbol
    assert length > 0 and 0 <= u < power and 0 <= v < power
    carry, d = divmod(u+rev(v, length, base), power)
    j, rem = divmod(v+rev(u, length, base), base)
    assert carry == 1 and rem == 0 and 0 <= d < power and 0 <= j < power
    assert [d//base**i % base+j//base**(length-1-i) % base for i in range(length)] == pattern
    return {'pair_count': length, 'power': power, 'U': u, 'V': v, 'D': d, 'J': j,
            'first_low_carry': 0, 'first_high_carry': 0,
            'second_low_carry': 1, 'second_high_remainder': 0}


def check_family(row):
    index = row['index']
    assert type(index) is int and index >= 2
    m, base = 4**index, 2*4**index-6
    assert row['base'] == base and row['scale'] == m
    pattern = []
    for r in range(index-1):
        pattern += [base-2*4**r-1, base+4**(r+1)-1]
    pattern += [base-m//2, base//2]
    assert row['pattern'] == pattern and len(pattern) == 2*index
    verify_path(base, pattern, row['states'])
    assert row['constants'] == constants(base, pattern)


def check_census(row):
    base = row['base']
    roots = {(1, 0, 0, h, h) for h in (0, 1)}
    target = (0, 0, 1, 1, 1)
    distances, queue = {q: 0 for q in roots}, deque(roots)
    while queue:
        source = queue.popleft()
        for _, following in stationary_edges(base, source):
            if following not in distances:
                distances[following] = distances[source]+1
                queue.append(following)
    assert row['head_found'] == (target in distances)
    if row['head_found']:
        verify_path(base, row['pattern'], row['states'])
        assert row['constants'] == constants(base, row['pattern'])
        assert row['minimal_pair_count_in_stationary_root_relation'] == len(row['pattern']) == distances[target]
    else:
        assert row['search_exhausted'] is True
        assert row['reachable_states'] == list(map(list, sorted(distances)))
    return len(distances)


def word(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def literal_step(value, width, base, kind):
    def add(digits, increment):
        out, carry = [], increment
        for left, right in zip(digits, reversed(digits)):
            carry, digit = divmod(left+right+carry, base)
            out.append(digit)
        return out, carry
    first, overflow = add(word(value, width, base), int(kind == 'P'))
    if overflow:
        return None
    second, overflow = add(first, int(kind == 'Q'))
    second.append(overflow)
    return sum(digit*base**i for i, digit in enumerate(second)), width+1


def literal_wrap(value, width, base, record, split):
    length = record['pair_count']
    low, high = word(record['D'], length, base), word(record['J'], length, base)[::-1]
    if split != 'fixed':
        sums = [x+y for x, y in zip(low, high)]
        low = [min(x, base-1) if split == 'low' else max(0, x-base+1) for x in sums]
        high = [s-x for s, x in zip(sums, low)]
    digits = low+word(value, width, base)+high[::-1]
    return sum(d*base**i for i, d in enumerate(digits)), len(digits)


def check_literals(record, cases):
    digest, count, excluded, rows = sha256(), 0, 0, []
    cases = [{'base': 3, 'constants': constants(3, [1])}, *cases]
    for case in cases:
        base, block = case['base'], case['constants']
        local = 0
        for width in range(4):
            power = base**width
            values = range(power) if power <= 250 else sorted({0, 1, power//3, power//2, power-2, power-1})
            for value in values:
                center = literal_step(value, width, base, 'Q')
                if center is None:
                    excluded += 1
                    continue
                expected = literal_wrap(*center, base, block, 'fixed')
                for split in ('fixed', 'low', 'high'):
                    source = literal_wrap(value, width, base, block, split)
                    output = literal_step(*source, base, 'P')
                    assert output == expected
                    digest.update((json.dumps([base, width, hex(value), split,
                                               [hex(source[0]), source[1]],
                                               [hex(output[0]), output[1]]])+'\n').encode())
                    count += 1
                    local += 1
        center, source = (0, 0), literal_wrap(0, 0, base, block, 'fixed')
        trace = []
        for _ in range(12):
            center = literal_step(*center, base, 'Q')
            if center is None:
                break
            source = literal_step(*source, base, 'P')
            assert source == literal_wrap(*center, base, block, 'fixed')
            trace.append(list(center))
        rows.append({'base': base, 'literal_controls': local,
                     'empty_center_defined_maps_checked': len(trace), 'center_trace': trace})
    assert record == {'literal_controls': count, 'undefined_inner_centers_not_used': excluded,
        'rows': rows, 'trace_digest_algorithm': 'sha256', 'trace_digest': digest.hexdigest()}
    return count


def symbolic_checks():
    """Check all four edge types as identities in independent variables M,q."""
    def linear(*terms):
        return tuple(sum(scale*term[i] for scale, term in terms) for i in range(3))
    b, one = (2, 0, -6), (0, 0, 1)
    half = Fraction(1, 2)
    rows = [
        ((1,0,0,1), (0,1,1,0), (0,2,-1), (2,-4,-6), (2,-2,-7), (2,-2,-6), (2,-2,-6), (2,-4,-6)),
        ((0,1,1,0), (1,0,0,1), (2,-4,-6), (0,8,-1), (2,4,-7), (0,4,-1), (0,4,-1), (0,8,-1)),
        ((1,0,0,1), (0,0,1,1), (half,0,-1), (1,0,-4), (3*half,0,-6), (3*half,0,-5), (3*half,0,-6), (1,0,-5)),
        ((0,0,1,1), (0,0,1,1), (1,0,-4), (0,0,1), (1,0,-3), (1,0,-3), (1,0,-3), (0,0,1)),
    ]
    for source, target, k, kk, s, u, v, a in rows:
        c,d,e,f = source
        cc,dd,ee,ff = target
        assert u == linear((1,s),(c,one),(-cc,b))
        assert v == linear((1,s),(dd,one),(-d,b))
        assert a == linear((1,u),(1,v),(e,one),(-ee,b))
        assert kk == linear((1,u),(1,v),(ff,one),(-f,b))
        assert s == linear((1,a),(1,k))
    assert pow(4, 25, 251) == 1 and pow(4, 4, 251) == 5
    assert pow(2, 50, 251) == 1 and pow(3, 50, 251) == 219
    return {'unbounded_affine_column_identities': 20,
            'fixed_divisor_congruences': 4,
            'digit_inequalities_and_induction_are_written_proof_obligations': True}


def critical_literal(value, width, base):
    def add(digits, increment):
        output, carry = [], increment
        for x,y in zip(digits,reversed(digits)):
            carry,digit = divmod(x+y+carry,base)
            output.append(digit)
        return output,carry
    h,overflow = add(word(value,width,base),0)
    if overflow != 1:
        return None
    output,overflow = add(h,1)
    if overflow:
        return None
    output.append(base-1)
    return sum(digit*base**i for i,digit in enumerate(output)),width+1


def check_critical_core(record):
    rows = []
    for base in range(2,17):
        defined = failed = 0
        for width in range(4):
            power = base**width
            for value in range(power):
                z = value+base*rev(value,width,base)+base-1-power
                raw = None
                if z >= 0:
                    assert z < base*power
                    result = z+rev(z,width+1,base)+1
                    if result < base*power:
                        raw = (result,width+1)
                outer = critical_literal((base-1)*power+value,width+1,base)
                if raw is None:
                    assert outer is None
                    failed += 1
                else:
                    assert outer == ((base-1)*base**raw[1]+raw[0],raw[1]+1)
                    defined += 1
        rows.append({'base':base,'defined':defined,'failed':failed})
    rebuilt = {'rows': rows, 'inputs':sum(r['defined']+r['failed'] for r in rows),
               'exact_source_domain_equivalence': True,
               'infinite_finite_seed_persistence_equivalent': True}
    assert record == rebuilt
    return rebuilt['inputs']


def validate(data, literals=True, hashes=True):
    assert data['schema'] == 'auxiliary-head-embeddings-v1'
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1169
    assert set(data['source_hashes']) == BOUND_FILES
    if hashes:
        for name, expected in data['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    assert data['family_base'] == '2*4^j-6' and data['family_index_minimum'] == 2
    assert data['family_head_pairs'] == '2j'
    assert [r['index'] for r in data['family_cases']] == [*range(2,9),28,53]
    for row in data['family_cases']:
        check_family(row)
    assert [r['base'] for r in data['stationary_head_census']] == list(range(2,201))
    states = sum(check_census(row) for row in data['stationary_head_census'])
    assert data['ternary_all_width_lifetime_upper_bound'] == 8
    prior = json.loads((ROOT/'results/odd_core_descent_validation.json').read_text())
    assert next(row for row in prior['plateau_bounds'] if row['base'] == 3)['all_width_plateau_bound'] == 9
    assert data['compatible_stationary_ray_subfamily'] == {
        'index_residue': 3, 'index_modulus': 25, 'fixed_modulus_divisor': 251, 'order_of_4': 25}
    for key in ('all_finite_centers_on_inner_domain', 'literal_fixed_head_identity'):
        assert data[key] is True
    for key in ('source_domain_equivalence_asserted', 'stationary_root_return_Q_heads_claimed',
                'one_fixed_finite_seed_infinite_survival_asserted',
                'ordinary_lychrel_existence_asserted', 'finite_controls_used_as_unbounded_proof'):
        assert data[key] is False
    result = {'status': 'auxiliary_head_embeddings_independently_verified' if literals else 'structural_checks_passed',
              'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
              'preserved_non_overview_bindings': 1169, 'imports_producer_arithmetic': False,
              'symbolic_checks': symbolic_checks(), 'complete_head_graphs': 199,
              'reachable_carry_states': states,
              'head_bases': [r['base'] for r in data['stationary_head_census'] if r['head_found']],
              'family_cases': len(data['family_cases']),
              'ternary_all_width_lifetime_upper_bound': 8,
              'ordinary_lychrel_existence_asserted': False,
              'one_fixed_finite_seed_infinite_survival_asserted': False}
    if literals:
        result['critical_core_conjugacy_controls'] = check_critical_core(data['critical_core_conjugacy'])
        result['literal_controls'] = check_literals(data['literal_controls'], data['family_cases'])
        rows = []
        for width in range(10):
            longest, witness = -1, None
            for value in range(3**width):
                count, current = 0, (value, width)
                while (following := literal_step(*current, 3, 'Q')) is not None:
                    count += 1
                    assert count <= 8
                    current = following
                if count > longest:
                    longest, witness = count, value
            rows.append({'width': width, 'inputs': 3**width,
                         'maximum_lifetime': longest, 'first_maximizer': witness})
        assert data['ternary_short_controls'] == rows
        result['ternary_literal_inputs'] = sum(row['inputs'] for row in rows)
    return result


def main():
    name = 'results/auxiliary_head_embeddings_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/name).read_bytes()))
    report = validate(data)
    report.update(certificate=name, certificate_sha256=sha256((ROOT/name).read_bytes()).hexdigest())
    (ROOT/'results/auxiliary_head_embeddings_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
