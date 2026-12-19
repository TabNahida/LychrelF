"""Independent full-column and exhaustive-carry audits of dyadic exits."""

from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from parametric_core_bases import Affine, Domain, odd_domain, transitions
from validate_base2906_carry_structure import (
    add, affine, edge, integer_return, record, restrict, saved_domain, scale)

ROOT = Path(__file__).resolve().parents[1]
BITS = tuple(product((0, 1), repeat=8))
LOOP = tuple(map(int, '00001100'))


def check_exits(rows):
    names = {'high': 'high_core_digit', 'low': 'low_core_digit',
             'z_low': 'z_low', 'z_high': 'z_high', 'f_low': 'f_low',
             'f_high': 'f_high', 'y_low': 'y_low', 'y_high': 'y_high'}
    checked, impossible = 0, 0
    for item in rows:
        source = item['state']
        p, t = affine(source['p']), affine(source['t'])
        domain = saved_domain(source['domain'])
        expected = {tuple(map(int, row['carries'])): row for row in item['outgoing']}
        observed = set()
        for bits in BITS:
            digits = edge(p, t, LOOP, bits)
            final = restrict(domain, list(digits.values()))
            checked += 1
            if final is None:
                impossible += 1
                assert bits not in expected
                continue
            observed.add(bits)
            saved = expected[bits]
            assert final == saved_domain(saved['domain'])
            assert all(digits[names[key]] == affine(value) for key, value in saved['digits'].items())
            assert affine(saved['p']) == digits['low_core_digit']
            assert affine(saved['t']) == digits['f_high']
            assert final[3] is None
            assert all(0 < value[0] < 1 for value in digits.values())
        assert observed == set(expected) and len(observed) == 16
        n = item['repetitions']
        assert n == source['repetitions']
        modulus = 2**(2*n+6)
        roots = {saved['domain']['residue'] for saved in expected.values()}
        assert len(roots) == 4
        canonical = expected[LOOP]['domain']['residue']
        assert (8*canonical*canonical+29*canonical+38) % modulus == 0
        for saved in expected.values():
            e, g, f, h = saved['parameters_e_g_f_h']
            assert saved['carries'] == f'0{g}0{f}1{e}0{h}'
            assert saved['domain']['modulus'] == modulus
            assert saved['domain']['residue'] == (canonical+(modulus//4)*(e-1+2*g)) % modulus
    return {'hierarchy_levels': len(rows), 'full_carry_assignments': checked,
            'impossible_assignments': impossible,
            'exact_outgoing_domains': checked-impossible}


def digest(frontier):
    raw = [[state[0].record(), state[1].record(), list(state[2:]), domain.record()]
           for state, domain in frontier]
    rows = sorted(json.dumps(row, sort_keys=True, separators=(',', ':')) for row in raw)
    return sha256(('\n'.join(rows)+'\n').encode()).hexdigest()


def check_suffixes(rows, source_rows):
    state_total, assignment_total, witness_total = 0, 0, 0
    for item in rows:
        n = item['repetitions']
        source = source_rows[n]['state']
        state = (Affine(*source['p']), Affine(*source['t']), *LOOP)
        d = source['domain']
        domain = Domain(d['residue'], d['modulus'], d['minimum_base'], d['maximum_base'])
        frontier = {(state, domain)}
        accepted = set()
        for depth, layer in enumerate(item['layers']):
            assert layer['depth'] == depth
            assert len(frontier) == layer['states']
            assert digest(frontier) == layer['frontier_sha256']
            state_total += len(frontier)
            following, edges = set(), 0
            for current, current_domain in frontier:
                odd = odd_domain(current, current_domain)
                if odd is not None:
                    assert odd.lower == odd.upper
                    accepted.add((depth, 'odd', odd.lower))
                if depth == item['maximum_suffix_depth']:
                    continue
                assignment_total += 256
                for target, target_domain, _, _, even in transitions(current, current_domain):
                    edges += 1
                    following.add((target, target_domain))
                    if even is not None:
                        assert even.lower == even.upper
                        accepted.add((depth+1, 'even', even.lower))
            assert edges == layer['outgoing_edges']
            frontier = following
        assert accepted == {(row['depth'], row['parity'], row['base']) for row in item['accepted']}
        for accepted_row in item['accepted']:
            check_witness(n, accepted_row)
            witness_total += 1
        print(json.dumps({'suffix_repetition': n, 'all_frontier_hashes_match': True}), flush=True)
    return {'complete_frontier_states': state_total,
            'exhaustive_carry_assignments_at_expanded_states': assignment_total,
            'integer_witnesses_replayed': witness_total,
            'maximum_repetitions': len(rows)-1, 'maximum_suffix_depth': 5,
            'base_cutoff': None, 'state_cap': None}


def check_witness(n, saved):
    # Rebuild the entire boundary prefix and suffix with Fraction columns.
    p, t = (F(1, 4), F(1, 2)), (F(1, 2), F(-1))
    old = tuple(map(int, '10001110'))
    domain, low, high = (2, 4, 2, None), [p], []
    suffix = saved['suffix']
    assert saved['depth'] == len(suffix)
    for bits in [LOOP]*(n+1)+[tuple(map(int, word)) for word in suffix]:
        previous = old
        digits = edge(p, t, old, bits)
        domain = restrict(domain, list(digits.values()))
        assert domain is not None
        p, t, old = digits['low_core_digit'], digits['f_high'], bits
        low.append(p)
        high.append(digits['high_core_digit'])
    if saved['parity'] == 'even':
        assert (old[0], old[1]) == (previous[1], previous[0])
        assert (old[2], old[3]) == (previous[3], previous[2])
        assert old[4] == old[5] and old[6] == old[7]
        equality = add(p, scale(-1, high[-1]))
        final = restrict(domain, [], equality)
        word = high+list(reversed(low[:-1]))
    else:
        assert old[0] == old[1] and old[2] == old[3]
        middle = add(scale(2, t), (F(-old[5]), F(old[4])))
        equality = add(scale(2, middle), (F(-old[7]), F(old[6])), scale(-1, p))
        final = restrict(domain, [middle], equality)
        word = high+list(reversed(low))
    base = saved['base']
    assert final == (0, 1, base, base)
    concrete = [a*base+c for a, c in word]
    assert all(value.denominator == 1 for value in concrete)
    witness = saved['integer_witness']
    assert witness['base'] == base and witness['width'] == len(concrete)
    assert witness['digits_most_first'] == list(map(int, concrete))
    integer_return(base, witness['digits_most_first'])


def main():
    path = 'results/dyadic_exits.json'
    report = json.loads((ROOT/path).read_text())
    for name, expected in report['sources_and_artifacts_sha256'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    frozen = json.loads((ROOT/'results/dyadic_hierarchy.json').read_text())
    rows = report['exit_controls']['profiles']
    assert len(rows) == 65 and report['exit_controls']['maximum_repetitions'] == 64
    assert [row['state'] for row in rows] == frozen['bounded_controls']['profiles']
    exit_check = check_exits(rows)
    suffix_check = check_suffixes(report['suffix_controls']['profiles'], rows)
    assert report['suffix_controls']['accepted_bases'] == [2, 27026]
    sources = [path, 'docs/dyadic-exits.md', 'scripts/validate_dyadic_exits.py',
               'scripts/validate_base2906_carry_structure.py', 'scripts/parametric_core_bases.py']
    result = {'status': 'independent_full_column_and_exhaustive_suffix_checks_passed',
        'exits': exit_check, 'suffixes': suffix_check,
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'The first-edge proof is all-index. The independently re-enumerated suffix statement has n<=8 and depth<=5, with no base cutoff. No arbitrary-suffix or all-index center exclusion is inferred.'}
    (ROOT/'results/dyadic_exits_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: value for key, value in result.items() if key != 'sources_and_artifacts_sha256'}))


if __name__ == '__main__':
    main()
