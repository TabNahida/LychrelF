"""Independent exact review controls for the large base-4073906 shell."""

from array import array
from fractions import Fraction as F
from hashlib import sha256
import gzip
from itertools import zip_longest
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BASE, WIDTH = 4073906, 791970


def add_words(*words, unit=0):
    digits, carry = array('I'), unit
    for column in zip_longest(*(reversed(word) for word in words), fillvalue=0):
        carry, digit = divmod(sum(column)+carry, BASE)
        digits.append(digit)
    while carry:
        carry, digit = divmod(carry, BASE)
        digits.append(digit)
    return digits[::-1]


def word_hash(word):
    digest = sha256()
    for offset in range(0, len(word), 8192):
        digest.update(''.join(f'{digit}\n' for digit in word[offset:offset+8192]).encode())
    return digest.hexdigest()


def number(word):
    result = 0
    for digit in word:
        assert 0 <= digit < BASE
        result = BASE*result+digit
    return result


def plus(*values):
    out = {}
    for value in values:
        for monomial, coefficient in value.items():
            out[monomial] = out.get(monomial, F(0))+coefficient
    return {key: value for key, value in out.items() if value}


def multiply_monomial(value, x, c, coefficient):
    return {(i+x, j+c, name): k*coefficient for (i, j, name), k in value.items()}


def concatenate(blocks, reverse=False):
    """Sum block contributions weighted by the product of later widths."""
    oriented = list(reversed(blocks)) if reverse else blocks
    suffix_x, suffix_c, suffix_factor = 0, 0, F(1)
    result = {}
    for kind, payload, width in reversed(oriented):
        if kind == 'outer':
            value = {(0, 0, ('r' if reverse else '')+payload): F(1)}
            dx, dc, factor = 0, 1, F(BASE if width == WIDTH else 1)
        elif kind == 'core':
            value = {(0, 0, '1'): F(number(payload[::-1] if reverse else payload))}
            dx, dc, factor = 0, 0, F(BASE**width)
        else:
            factor = F(BASE)**width
            value = {(1, 0, '1'): factor, (0, 0, '1'): F(-1)} if payload else {}
            dx, dc = 1, 0
        result = plus(result, multiply_monomial(value, suffix_x, suffix_c, suffix_factor))
        suffix_x, suffix_c = suffix_x+dx, suffix_c+dc
        suffix_factor *= factor
    return result


def reduced(poly):
    substitutions = {
        'p': {(0, 0, 'u'): 1, (0, 0, '1'): 1, (0, 0, 'rv'): BASE},
        't': {(0, 0, 'v'): 1, (0, 0, 'ru'): 1},
        'rp': {(0, 1, '1'): BASE, (0, 0, 'ru'): -1},
        'rt': {(0, 0, 'u'): BASE-1, (0, 0, '1'): BASE-2, (0, 0, 'rv'): -BASE},
    }
    result = {}
    for (x, c, name), coefficient in poly.items():
        value = substitutions.get(name, {(0, 0, name): 1})
        result = plus(result, multiply_monomial(value, x, c, coefficient))
    return result


def symbolic_controls(core, saved):
    u, v, p, t = [('outer', name, width) for name, width in
                   (('u', WIDTH), ('v', WIDTH-1), ('p', WIDTH), ('t', WIDTH))]
    w, z, f, y = [('core', core[name], len(core[name])) for name in ('W', 'Z', 'F', 'Y')]
    phases = [[u, ('run', BASE-1, 0), w, ('run', 0, 0), v],
              [p, ('run', 0, -1), z, ('run', BASE-1, -1), t],
              [u, ('run', BASE-1, 0), f, ('run', 0, 0), v],
              [p, ('run', 0, -1), y, ('run', BASE-1, -1), t]]
    values = [concatenate(blocks) for blocks in phases]
    reversals = [concatenate(blocks, True) for blocks in phases]
    for phase in range(4):
        target = values[phase+1] if phase < 3 else {
            (x, c, name): coefficient*BASE**x for (x, c, name), coefficient in values[0].items()}
        assert reduced(plus(values[phase], reversals[phase], multiply_monomial(target, 0, 0, -1))) == {}
    for actual, key in ((values, 'literal_value_polynomials'), (reversals, 'literal_reversal_polynomials')):
        reconstructed = [{(x, c, name): F(coefficient) for x, c, name, coefficient in row}
                         for row in saved[key]]
        assert actual == reconstructed
    return {'literal_polynomials_independently_reconstructed': 8, 'all_parameter_identities': 4,
            'domain': 'Every integer k>=1, including the empty-run boundary.'}


def main():
    family_path = 'results/base4073906_shell_family.json'
    validation_path = 'results/base4073906_shell_validation.json'
    family = json.loads((ROOT/family_path).read_text())
    validation = json.loads((ROOT/validation_path).read_text())
    for item in (family, validation):
        for name, expected in item['sources_sha256'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == expected, name
    modulus, order, logarithm = 2*BASE+7, 3896772, 3104802
    factors = [2, 3, 11, 53, 557]
    assert 4*3*11*53*557 == order and modulus == 23*354253
    assert all(all(p % d for d in range(2, 1+int(p**0.5))) for p in factors)
    assert pow(-2, order, modulus) == 1
    checked = {p: pow(-2, order//p, modulus) for p in factors}
    assert all(value != 1 for value in checked.values()) and checked[2] != modulus-1
    assert 0 < logarithm < order and pow(-2, logarithm, modulus) == 3
    assert order-logarithm == WIDTH
    assert pow(-2, 25780, 105739) == 1 and pow(3, 25780, 105739) == 54160 != 1
    seed_path = family['seed_digits_file']
    assert sha256((ROOT/seed_path).read_bytes()).hexdigest() == family['seed_digits_file_sha256']
    with gzip.open(ROOT/seed_path, 'rt', encoding='ascii') as source:
        seed = array('I', (int(line) for line in source))
    assert len(seed) == 2*WIDTH+18 == 1583958 and all(d < BASE for d in seed)
    assert word_hash(seed) == family['seed']['ascii_line_fingerprint']
    U, V = seed[:WIDTH], seed[-(WIDTH-1):]
    backward, scalar, prior_parity = array('I'), BASE//2-1, 0
    scalar_hash = sha256()
    for index in range(WIDTH-2):
        parity = scalar % 2
        d, remainder = divmod(scalar+parity-4*prior_parity, 2)
        assert remainder == 0 and 0 <= d < BASE and 0 < scalar <= 2*BASE
        assert (scalar == 2*BASE-2) == (index == WIDTH-3)
        backward.append(d)
        scalar_hash.update(f'{scalar}\n'.encode())
        scalar, prior_parity = (2*BASE-2-scalar+(2*BASE+7)*parity)//2, parity
    assert U == array('I', [1])+backward[::-1]+array('I', [BASE//2-1])
    assert scalar_hash.hexdigest() == family['outer_scalar_ascii_fingerprint']
    P = array('I', (BASE-1-digit for digit in U))
    P[0] += 1
    Q = add_words(V, U[::-1])
    assert len(P) == len(Q) == WIDTH
    assert P == add_words(U, V[::-1]+array('I', [0]), unit=1)
    assert Q == add_words(V, U[::-1])
    assert add_words(P, Q[::-1], unit=1) == add_words(U, unit=1)+array('I', [0])
    assert add_words(P[::-1], U[::-1]) == array('I', [1])+array('I', [0])*WIDTH
    for name, word in zip(('U', 'V', 'P', 'Q'), (U, V, P, Q)):
        assert word_hash(word) == family['outer_words'][name]['ascii_line_fingerprint']
    endpoints = [[U[0], V[-1]], [P[0], Q[-1]]]
    assert endpoints == [[1, BASE-3], [BASE-1, BASE-2]]
    assert all(first != last and first != 0 for first, last in endpoints)
    core = family['core_words']
    words = [core[name] for name in ('W', 'Z', 'F', 'Y', 'G')]
    assert list(map(len, words)) == [17, 18, 18, 19, 19]
    assert seed[WIDTH] == BASE-1 and list(seed[WIDTH+1:WIDTH+18]) == words[0] and seed[WIDTH+18] == 0
    for phase in range(4):
        left, right = words[phase:phase+2]
        x, reverse = number(left), number(left[::-1])
        expected = x+BASE*reverse+BASE-1-BASE**len(left) if phase % 2 == 0 else x+reverse+1
        assert 0 <= expected < BASE**len(right) and expected == number(right)
    assert words[-1] == [BASE-1]+words[0]+[0]
    classification = json.loads((ROOT/'results/terminal_core_layers_width17.json').read_text())
    layers_check = json.loads((ROOT/'results/terminal_core_layers_validation.json').read_text())
    assert classification['cap'] is None and classification['minimum_widths_proved']
    assert classification['maximum_core_width'] == 17 and classification['base_cutoff'] is None
    assert layers_check['minimum_widths'][str(BASE)] == 17
    assert any(row['integer_witness']['base'] == BASE and row['integer_witness']['digits_most_first'] == words[0]
               for row in classification['accepting_paths'])
    sources = [family_path, validation_path, seed_path, 'docs/base4073906-shell-family.md',
               'scripts/certify_base4073906_shell.py', 'scripts/validate_base4073906_shell.py',
               'docs/outer-base-arithmetic.md', 'results/terminal_core_layers_width17.json',
               'results/terminal_core_layers_validation.json', 'docs/base4073906-shell-review.md',
               'scripts/review_base4073906_shell.py']
    result = {'status': 'independent_conceptual_review_and_exact_family_controls_passed',
        'conceptual_defects_found': [], 'owner_files_modified': False,
        'modular_controls': {'exact_order': order, 'log_three': logarithm, 'prime_divisor_checks': checked,
                             'shortest_outer_width': WIDTH, 'minus_one_absent': True},
        'complete_seed_digits_checked': len(seed), 'outer_scalar_states': WIDTH-2,
        'outer_integer_equations': 4, 'core_half_steps': 4,
        'symbolic_controls': symbolic_controls(core, validation['symbolic']),
        'nonpalindrome_endpoints': endpoints, 'minimum_core_width_dependency': 17,
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'Every family parameter k>=1 and every ordinary addition. The core minimum is architecture-specific; no globally minimal seed or decimal-base conclusion is asserted.'}
    (ROOT/'results/base4073906_shell_review.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'complete_seed_digits_checked', 'outer_integer_equations', 'symbolic_controls')}))


if __name__ == '__main__':
    main()
