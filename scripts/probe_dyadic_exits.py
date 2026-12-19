"""Exact all-choice exits of the dyadic hierarchy, plus bounded suffix controls."""

from fractions import Fraction
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.dyadic_hierarchy import profiles
from parametric_core_bases import Affine, BASE, Domain, check_word, odd_domain, starts
from parametric_core_recurrence import transitions

LOOP = '00001100'


def state_domain(row):
    raw = row['domain']
    return ((Affine(*row['p']), Affine(*row['t']), *map(int, LOOP)),
            Domain(raw['residue'], raw['modulus'], raw['minimum_base'], raw['maximum_base']))


def exit_rows(row, following):
    state, domain = state_domain(row)
    p, t = state[:2]
    d = row['domain']['modulus']
    result = []
    for e, g, f, h in product((0, 1), repeat=4):
        high = p+h
        fl = BASE-t+(p-1-e)/2
        low = (fl-g)/2-p-h
        digits = {'high': high, 'low': low, 'z_low': (fl-g)/2,
                  'z_high': (fl+g)/2, 'f_low': fl, 'f_high': fl+f,
                  'y_low': (p+1-e)/2, 'y_high': (p-1+e)/2}
        residue = (following['domain']['residue']+d*(e-1+2*g)) % (4*d)
        exact = Domain(residue, 4*d, domain.lower).bounded()
        for digit in digits.values():
            assert 0 < Fraction(digit.a, digit.denominator) < 1
            exact = exact.digit(digit)
            assert exact is not None
            # The explicit residue already enforces every digit's integrality.
            assert exact.integral(digit) == exact
        result.append({'carries': f'0{g}0{f}1{e}0{h}',
                       'parameters_e_g_f_h': [e, g, f, h],
                       'p': low.record(), 't': (fl+f).record(),
                       'digits': {key: value.record() for key, value in digits.items()},
                       'domain': exact.record()})
    return sorted(result, key=lambda item: item['carries'])


def frontier_digest(frontier):
    records = [[state[0].record(), state[1].record(), list(state[2:]), domain.record()]
               for state, domain in frontier]
    ordered = sorted(json.dumps(row, sort_keys=True, separators=(',', ':')) for row in records)
    return sha256(('\n'.join(ordered)+'\n').encode()).hexdigest()


def witness(repetitions, suffix, parity, base):
    state, domain = starts()[2], Domain()
    low, high = [state[0]], []
    path = [LOOP]*(repetitions+1)+suffix
    for bits in path:
        matches = [item for item in transitions(state, domain)
                   if ''.join(map(str, item[0][2:])) == bits]
        assert len(matches) == 1
        state, domain, lo, hi, _ = matches[0]
        low.append(lo)
        high.append(hi)
    word = high+list(reversed(low[:-1] if parity == 'even' else low))
    return check_word(base, [digit.value(base) for digit in word])


def suffix_probe(row, maximum_depth=5):
    repetitions = row['repetitions']
    state, domain = state_domain(row)
    frontier = {(state, domain): []}
    layers, accepted = [], []
    for depth in range(maximum_depth+1):
        following, edges = {}, 0

        def save(accepted_domain, path, parity):
            if accepted_domain is None:
                return
            assert accepted_domain.lower == accepted_domain.upper
            accepted.append({'depth': len(path), 'parity': parity,
                             'base': accepted_domain.lower, 'suffix': path,
                             'integer_witness': witness(repetitions, path, parity, accepted_domain.lower)})

        for (current, current_domain), path in frontier.items():
            save(odd_domain(current, current_domain), path, 'odd')
            if depth == maximum_depth:
                continue
            for target, target_domain, _, _, even in transitions(current, current_domain):
                edges += 1
                extended = path+[''.join(map(str, target[2:]))]
                save(even, extended, 'even')
                following.setdefault((target, target_domain), extended)
        layers.append({'depth': depth, 'states': len(frontier), 'outgoing_edges': edges,
                       'frontier_sha256': frontier_digest(frontier)})
        frontier = following
    return {'repetitions': repetitions, 'maximum_suffix_depth': maximum_depth,
            'layers': layers, 'accepted': accepted}


def main():
    if sys.argv[1:]:
        raise SystemExit('this certificate writer takes no arguments')
    rows = profiles(65)
    exits = [{'repetitions': row['repetitions'], 'state': row,
              'outgoing': exit_rows(row, following)} for row, following in zip(rows[:65], rows[1:])]
    suffixes = [suffix_probe(row) for row in rows[:9]]
    sources = ['docs/dyadic-exits.md', 'scripts/probe_dyadic_exits.py',
               'lychrelf/dyadic_hierarchy.py', 'docs/dyadic-hierarchy.md',
               'results/dyadic_hierarchy.json', 'results/dyadic_hierarchy_validation.json',
               'scripts/parametric_core_bases.py', 'scripts/parametric_core_recurrence.py']
    result = {'status': 'all_index_exit_normal_form_with_exact_finite_controls',
        'all_index_theorem': {'source_carries': LOOP, 'target_pattern': '0g0f1e0h',
            'parameters': 'e,g,f,h in {0,1}', 'outgoing_families': 16,
            'residue_formula': '(r_(n+1)+d_n*(e-1+2*g)) modulo (4*d_n)',
            'each_family_has_unbounded_legal_tail': True,
            'fixed_base_maximum_outgoing_choices': 4,
            'fixed_base_parity_rules': 'e=1-(p mod2); F=b-t+(p-1-e)/2; g=F mod2',
            'all_suffix_classification_claimed': False},
        'exit_controls': {'maximum_repetitions': 64, 'profiles': exits},
        'suffix_controls': {'maximum_repetitions': 8, 'maximum_suffix_depth': 5,
            'base_cutoff': None, 'state_cap': None, 'profiles': suffixes,
            'accepted_bases': sorted({a['base'] for row in suffixes for a in row['accepted']})},
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'All-n classification of the next carry edge only. The all-choice suffix exploration is bounded by n<=8 and depth<=5, with no base cutoff; it is not an all-n or arbitrary-suffix exclusion.'}
    (ROOT/'results/dyadic_exits.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status': result['status'], 'outgoing_profiles': len(exits),
                      'outgoing_families_checked': sum(len(row['outgoing']) for row in exits),
                      'suffix_profiles': len(suffixes),
                      'suffix_accepted_bases': result['suffix_controls']['accepted_bases']}))


if __name__ == '__main__':
    main()
