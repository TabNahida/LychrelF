"""Exact finite-center stationary block gate and an affine two-pair jump.

The note supplies the all-base, all-width proof. Independent whole-integer
controls check complete small radial profiles and targeted critical windows.
The uniform actual-image example is proved by affine carry inequalities.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import root_cycle
from scripts.verify_stationary_defect_repair_gate import witnesses

NOTE = ROOT / "docs/stationary-block-repair-gate.md"
REPORT = ROOT / "results/stationary_block_repair_gate.json"


def block_gate(base, walk, pairs, tail_summary):
    """Whether the literal source pairs/tail output this stationary prefix.

    At least one genuine pair is required. The tail summary is that of the
    retained interior AFTER all supplied pairs, including the empty case.
    """
    assert pairs
    length, m = len(walk), base//2
    second = []
    for i, x in enumerate(pairs):
        row = walk[i % length]
        d, s = row['state'][1], row['input_symbol']
        if x == s:
            second.append(1-d)
        elif x == s+(2*d-1)*m:
            second.append(d)
        else:
            return False
    after = walk[len(pairs) % length]['state']
    a, d = after[:2]
    if tail_summary[3*a] != d:
        return False
    final_second = tail_summary[3*a+1+second[-1]]
    for i, f in enumerate(second):
        row = walk[i % length]
        if row['second_sum'] != base-1:
            continue
        left = 1 if i == 0 else second[i-1]
        right = final_second if i+1 == len(pairs) else second[i+1]
        if row['state'][0] == 0 and f == 1 and (left != 1 or right != 1):
            return False
        if row['state'][0] == 1 and f == 0 and (left != 0 or right != 0):
            return False
    return True


def integer_value(word, base):
    out = 0
    for digit in reversed(word):
        out = base*out+digit
    return out


def integer_digits(value, width, base):
    out = []
    for _ in range(width):
        value, digit = divmod(value, base)
        out.append(digit)
    assert value == 0
    return tuple(out)


def reverse(value, width, base):
    out = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        out = base*out+digit
    assert value == 0
    return out


def integer_summary(word, base):
    width, B = len(word), base**len(word)
    total = integer_value(word, base)+integer_value(word[::-1], base)
    out = []
    for alpha in (0, 1):
        e, v = divmod(total+alpha, B)
        second = v+reverse(v, width, base)
        out.extend((e, second//B, (second+1)//B))
    return tuple(out)


def integer_q(word, base):
    width = len(word)
    v = integer_value(word, base)+integer_value(word[::-1], base)
    if v >= base**width:
        return None
    return integer_digits(v+reverse(v, width, base)+1, width+1, base)


def radial(word):
    return tuple(word[i]+word[-1-i] for i in range(len(word)//2))


def realize(pairs, center, base):
    word = tuple(center)
    for x in reversed(pairs):
        low = min(x, base-1)
        word = (low,)+word+(x-low,)
    return word


def profile_words(base, width):
    for pairs in product(range(2*base-1), repeat=width//2):
        for digit in range(base) if width % 2 else (None,):
            yield realize(pairs, () if digit is None else (digit,), base)


def matching(word, walk, base, modular=False, lifted=False):
    m, length = base//2, len(walk)
    for i, x in enumerate(radial(word)):
        row = walk[i % length]
        s, d = row['input_symbol'], row['state'][1]
        good = (x-s) % m == 0 if modular else (
            x in (s, s+(2*d-1)*m) if lifted else x == s)
        if not good:
            return i
    return len(word)//2


def complete_small_controls():
    records = []
    for base, maximum in ((5, 6), (9, 5), (19, 4)):
        walk = root_cycle(base)
        profiles = cuts = successes = 0
        for width in range(1, maximum+1):
            for word in profile_words(base, width):
                profiles += 1
                output = integer_q(word, base)
                out_pairs = () if output is None else radial(output)
                for j in range(1, width//2+1):
                    tail = word[j:width-j]
                    got = block_gate(base, walk, radial(word)[:j], integer_summary(tail, base))
                    expected = (output is not None and out_pairs[:j] == tuple(
                        walk[i % len(walk)]['input_symbol'] for i in range(j)))
                    assert got == expected, (base, word, j, got, expected)
                    cuts += 1
                    successes += got
                if output is not None:
                    exact_after = matching(output, walk, base)
                    count = width//2
                    for flag in ('modular', 'lifted'):
                        before = matching(word, walk, base, **{flag: True})
                        bound = before+int(width % 2 == 1 and before == count)
                        assert exact_after <= bound
        records.append({'base': base, 'max_source_width': maximum,
                        'complete_radial_profiles': profiles, 'genuine_cut_checks': cuts,
                        'matching_cut_successes': successes})
    return records


def targeted_critical_controls():
    """Vary only critical neighborhoods and boundary bits, not 2^L words."""
    records = []
    for base in (5, 9, 19, 51, 147, 515):
        walk = root_cycle(base)
        critical = [i for i, row in enumerate(walk) if row['second_sum'] == base-1]
        tails = witnesses(base)
        lengths = sorted({1, 2, 3, len(walk), len(walk)+1} |
                         {i+offset for i in critical for offset in (1, 2, 3)})
        cases = repairs = critical_last = 0
        for j in lengths:
            variable = sorted({i for c in critical for i in (c-1, c, c+1)
                               if 0 <= i < j} | set(range(min(j, 3))) |
                              {j-1})
            # Distinct critical neighborhoods are separated. At most ten
            # bits are varied in these selected bases; no orbit enumeration.
            assert len(variable) <= 10
            for choices in product((0, 1), repeat=len(variable)):
                defects = dict(zip(variable, choices))
                pairs = tuple(row['input_symbol']+(2*row['state'][1]-1)*(base//2)*defects.get(i, 0)
                              for i in range(j) for row in (walk[i % len(walk)],))
                for summary, tail in tails.items():
                    word = realize(pairs, tail, base)
                    output = integer_q(word, base)
                    actual = output is not None and radial(output)[:j] == tuple(
                        walk[i % len(walk)]['input_symbol'] for i in range(j))
                    got = block_gate(base, walk, pairs, summary)
                    assert got == actual, (base, j, choices, summary)
                    cases += 1
                    repairs += got
                    critical_last += walk[(j-1) % len(walk)]['second_sum'] == base-1
        records.append({'base': base, 'critical_phases': critical,
                        'prefix_lengths': lengths, 'actual_tail_summaries': len(tails),
                        'integer_cases': cases, 'matching_cases': repairs,
                        'last_column_critical_cases': critical_last})
    return records


AFFINE_PREDECESSOR = ((8, -1), (16, 2), (16, 2), (2, 5), (4, -8), (4, 5), (0, 0))
AFFINE_SOURCE = ((16, 0), (8, 9), (8, -17), (8, 22), (8, -17), (8, 9), (16, -1), (0, 0))
AFFINE_TARGET = ((16, -1), (0, 8), (16, -16), (0, 6), (0, 5),
                 (16, -17), (0, 8), (16, -1), (0, 1))


def affine_nonnegative(x):
    return x[0] >= 0 and 3*x[0]+x[1] >= 0


def affine_digit(x, inequalities):
    complement = (16-x[0], 2-x[1])
    assert affine_nonnegative(x) and affine_nonnegative(complement), x
    inequalities.add((x, complement))


def affine_add(word, incoming, inequalities):
    answer, carries = [], [incoming]
    for x, y in zip(word, reversed(word)):
        total = (x[0]+y[0], x[1]+y[1]+incoming)
        outgoing = (3*total[0]+total[1])//51
        assert outgoing in (0, 1)
        digit = (total[0]-16*outgoing, total[1]-3*outgoing)
        affine_digit(digit, inequalities)
        answer.append(digit)
        carries.append(outgoing)
        incoming = outgoing
    return tuple(answer), incoming, carries


def affine_q(word, inequalities):
    first, overflow, carries1 = affine_add(word, 0, inequalities)
    assert overflow == 0
    second, final, carries2 = affine_add(first, 1, inequalities)
    return second+((0, final),), {'first_digits': first, 'first_carries': carries1,
                                 'second_carries': carries2}


def uniform_jump_certificate():
    inequalities = set()
    for word in (AFFINE_PREDECESSOR, AFFINE_SOURCE, AFFINE_TARGET):
        for digit in word:
            affine_digit(digit, inequalities)
    source, first = affine_q(AFFINE_PREDECESSOR, inequalities)
    target, second = affine_q(source, inequalities)
    assert source == AFFINE_SOURCE and target == AFFINE_TARGET
    numeric = []
    for t in (3, 9, 32, 10**18):
        base = 16*t+3
        words = [tuple(a*t+c for a, c in recipe) for recipe in
                 (AFFINE_PREDECESSOR, AFFINE_SOURCE, AFFINE_TARGET)]
        assert integer_q(words[0], base) == words[1]
        assert integer_q(words[1], base) == words[2]
        assert integer_summary(words[1][3:-3], base) == (1, 0, 0, 1, 0, 0)
        # The first-three reference symbols hold whenever this base is
        # stationary-positive. Positivity is not assumed for huge t here.
        assert radial(words[1])[:3] == (base-3, base+4+base//2, base-11)
        assert radial(words[2])[:3] == (base-3, base+4, base-11)
        numeric.append({'t': t, 'base': base, 'widths': list(map(len, words))})
    roots = []
    for base in (51, 147, 515):
        t = (base-3)//16
        walk = root_cycle(base)
        assert walk and [row['input_symbol'] for row in walk[:3]] == [base-3, base+4, base-11]
        words = [tuple(a*t+c for a, c in recipe) for recipe in (AFFINE_SOURCE, AFFINE_TARGET)]
        assert [matching(word, walk, base) for word in words] == [1, 3]
        assert walk[3]['input_symbol'] >= base
        roots.append({'base': base, 'stationary_first_four': [r['input_symbol'] for r in walk[:4]],
                      'source_matching_prefix': 1, 'target_matching_prefix': 3})
    return {'scope': 'b=16*t+3, integer t>=3; stationary matching claims require stationary positivity',
            'predecessor_affine_digits_low_first': AFFINE_PREDECESSOR,
            'source_affine_digits_low_first': AFFINE_SOURCE,
            'target_affine_digits_low_first': AFFINE_TARGET,
            'first_map': first, 'second_map': second,
            'digit_range_inequalities': [
                {'digit': x, 'complement': y,
                 'digit_slope_and_at_t3': [x[0], 3*x[0]+x[1]],
                 'complement_slope_and_at_t3': [y[0], 3*y[0]+y[1]]}
                for x, y in sorted(inequalities)],
            'independent_integer_controls': numeric, 'stationary_root_controls': roots,
            'retained_widths': [7, 8, 9], 'exact_matching_prefix_lengths_source_target': [1, 3],
            'short_K3_or_K4_ancestry_claimed': False}


def local_reference_checks():
    rows = []
    for base in (5, 9, 13, 19, 49, 51, 147, 515):
        walk = root_cycle(base)
        checks = 0
        for row in walk:
            a, d, e, f, p = row['state']
            D = row['target_state'][1]
            for defect in (0, 1):
                x = row['input_symbol']+(2*d-1)*(base//2)*defect
                expected = d if defect else 1-d
                assert 0 <= x <= 2*base-2 and x != base-1
                assert (x < base-1) == (d == 0)
                for incoming in (0, 1):
                    assert (x+incoming)//base == d
                U = 2*x+a+D-2*base*d
                neutral = U == base-1
                assert neutral == (not defect and row['second_sum'] == base-1)
                for low_carry, high_carry in product((0, 1), repeat=2):
                    E, F = (U+low_carry)//base, (U+high_carry)//base
                    assert (E == F == expected) == (
                        not neutral or low_carry == high_carry == expected)
                    checks += 1
        rows.append({'base': base, 'root_length': len(walk), 'local_carry_checks': checks})
    return rows


def main():
    report = {'theorem_scope': 'all stationary-positive odd bases, all positive genuine-pair prefix lengths, all retained finite tails',
              'genuine_pair_width_guard': 'n>=2*j',
              'boundary_first_carry_required': True,
              'boundary_second_carry_only_when_last_column_critical_and_unchanged': True,
              'exact_finite_center_iff': True,
              'local_reference_controls': local_reference_checks(),
              'complete_small_controls': complete_small_controls(),
              'targeted_critical_controls': targeted_critical_controls(),
              'uniform_actual_image_two_pair_jump': uniform_jump_certificate(),
              'modular_and_two_symbol_prefix_ceiling': 'E(Q(C))<=P(C)+[n odd and P(C)=floor(n/2)]; P is either prefix notion',
              'limits': ['No unit-growth or P<=E+1 invariant.',
                         'Uniform width7 predecessor is not asserted to descend from K3 or K4.',
                         'No invariant preventing critical-cut crossings, short-kernel return exclusion, or ordinary Lychrel claim.']}
    paths = (Path(__file__), NOTE,
             ROOT/'docs/odd-stationary-preimages.md', ROOT/'docs/stationary-defect-repair-gate.md',
             ROOT/'lychrelf/auxiliary_stationary_rays.py', ROOT/'scripts/verify_stationary_defect_repair_gate.py')
    report['source_sha256'] = {str(p.relative_to(ROOT)): sha256(p.read_bytes()).hexdigest() for p in paths}
    REPORT.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'report': str(REPORT.relative_to(ROOT)),
                      'small_profiles': sum(r['complete_radial_profiles'] for r in report['complete_small_controls']),
                      'genuine_cut_checks': sum(r['genuine_cut_checks'] for r in report['complete_small_controls']),
                      'critical_window_cases': sum(r['integer_cases'] for r in report['targeted_critical_controls']),
                      'uniform_jump': [1, 3]}, sort_keys=True))


if __name__ == '__main__':
    main()
