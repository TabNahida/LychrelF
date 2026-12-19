"""Affine finite-center words at every width above a late-critical prefix."""
import gzip
import json
from pathlib import Path
from .auxiliary_stationary_rays import q_step

ROOT = Path(__file__).resolve().parents[1]
BASE = (4, 0, -1)
ZERO = (0, 0, 0)


def add(*forms):
    return tuple(sum(xs) for xs in zip(*forms))


def scale(form, factor):
    return tuple(factor*x for x in form)


def value(form, h, k):
    return form[0]*h+form[1]*k+form[2]


def nonnegative(form, parity):
    """Check the whole cone h>=2k+c and k>=k0, not sampled exponents."""
    a, b, c = form
    k0, offset = (4, 4) if parity == 0 else (5, 5)
    return a >= 0 and 2*a+b >= 0 and (2*a+b)*k0+a*offset+c >= 0


def digit(form, parity):
    return nonnegative(form, parity) and nonnegative(add(BASE, (0, 0, -1), scale(form, -1)), parity)


def stack(parity):
    return ([(0,0,0,0,(1,1,0)), (0,1,1,0,ZERO), (0,0,1,1,(0,0,1))]
            if parity == 0 else
            [(0,1,1,1,(3,1,0)), (1,0,1,1,(0,0,1)), (0,0,1,1,(0,0,1))])


def source_word(parity, center_length):
    if type(center_length) is not int or center_length < 1:
        raise ValueError('a positive center length is required')
    if center_length == 1:
        return [(1 if parity == 0 else 3, 0, -1)]
    if parity == 0:
        return [(2,0,-1)]+[ZERO]*(center_length-1)
    return [(4,0,-2)]*(center_length-1)+[(2,0,0)]


def addition(word, incoming, outgoing, parity):
    k = 8+parity
    h = 3*2**(k-2)
    base, carry, carries, output = 4*h-1, incoming, [incoming], []
    for low, high in zip(word, reversed(word)):
        total = add(low, high, (0,0,carry))
        carry = value(total, h, k)//base
        assert carry in (0,1)
        result = add(total, scale(BASE, -carry))
        assert digit(result, parity)
        carries.append(carry)
        output.append(result)
    assert carry == outgoing
    return {'input': word, 'output': output, 'carries': carries}


def symbolic_case(parity, center_length):
    word = source_word(parity, center_length)
    stages, rows = [word], []
    for a,d,e,f,pending in stack(parity):
        first = addition(word, a, d, parity)
        second = addition(first['output'], e, f, parity)
        word = second['output']+[pending]
        rows.append({'first': first, 'second': second})
        stages.append(word)
    return {'center_length': center_length, 'stages': stages, 'rows': rows}


def pumping(case):
    """Insert a constant symbol at column six in every addition pass."""
    position = 6
    records = []
    for row in case['rows']:
        for entry in (row['first'], row['second']):
            word, target, carries = entry['input'], entry['output'], entry['carries']
            symbol, emitted = word[position], target[position]
            left, right = sorted((position, len(word)-position))
            assert all(item == symbol for item in word[left:right])
            assert all(item == emitted for item in target[left:right])
            carry = carries[position]
            assert add(scale(symbol,2),(0,0,carry),scale(BASE,-carry)) == emitted
            records.append({'input_symbol':symbol, 'output_symbol':emitted,'fixed_carry':carry})
    return {'center_length': case['center_length'], 'insertion_index':position,
            'extra_repetitions_minimum':0, 'addition_loops':records}


def evaluated_stages(parity, center_length, k):
    h = 3*2**(k-2)
    case = symbolic_case(parity, min(center_length,12))
    result = []
    for word in case['stages']:
        if center_length > 12:
            word = word[:6]+[word[6]]*(center_length-12)+word[6:]
        result.append([value(item,h,k) for item in word])
    return result


def literal_controls():
    prior = json.loads(gzip.decompress((ROOT/'results/odd_late_critical_certificate.json.gz').read_bytes()))
    chains = {row['exponent']: row for row in prior['complete_controls']}
    controls = []
    for k in (8,9,10):
        chain = chains[k]
        b, length, outer = chain['base'], chain['pair_count'], chain['third_word']
        low = [min(x,b-1) for x in outer]
        high = [x-y for x,y in zip(outer,low)]
        for n in (1,2,3,12,17):
            centers = evaluated_stages(k%2,n,k)
            digits = low+centers[0]+high[::-1]
            integer = sum(d*b**i for i,d in enumerate(digits))
            width, states = len(digits), [digits]
            for _ in range(3):
                integer, width = q_step(integer,width,b)
                rem, digits = integer, []
                for _ in range(width):
                    rem,d = divmod(rem,b); digits.append(d)
                assert rem == 0
                states.append(digits)
            assert [digits[length:len(digits)-length] for digits in states] == centers
            controls.append({'exponent':k,'center_length':n,'source_width':2*length+n,
                             'digit_states':states,'first_entry_time':3})
    return controls


def build():
    families = []
    for parity in (0,1):
        cases = [symbolic_case(parity,n) for n in range(1,13)]
        families.append({'exponent_parity':parity,'minimum_exponent':4+parity,
            'h_minus_twice_k_minimum':4+parity,
            'terminal_stack':stack(parity), 'cases':cases,
            'pumping':pumping(cases[-1]),
            'one_digit_interval': (
                'h-floor((k+2)/4) <= z <= h-1' if parity == 0 else
                '3*h-1 <= z <= 13*h/4-floor((k+11)/4)')})
    return {'schema':'odd-late-center-words-v1', 'families':families,
        'literal_controls':literal_controls(),
        'one_digit_controls':one_digit_controls(),
        'base_scope':'stationary-positive b=3*2**k-1, k>=4',
        'actual_first_entry_time':3,'all_initial_widths':'n>=2*L+1',
        'every_positive_center_length_realized':True,
        'one_digit_classification_scope':'the prescribed three terminal carry states',
        'global_minimum_width_asserted':False,'uniform_maximum_delay_asserted':False,
        'arbitrary_Q_termination_asserted':False,'ordinary_lychrel_existence_asserted':False}


def one_digit_controls():
    records = []
    for k in range(4,11):
        h, b = 3*2**(k-2), 3*2**k-1
        accepted = []
        for z in range(b):
            word = [z]
            valid = True
            for a,d,e,f,p in stack(k%2):
                for initial, terminal in ((a,d),(e,f)):
                    carry, output = initial, []
                    for x,y in zip(word,reversed(word)):
                        carry,digit_value = divmod(x+y+carry,b)
                        output.append(digit_value)
                    if carry != terminal:
                        valid = False
                        break
                    word = output
                if not valid:
                    break
                word = word+[value(p,h,k)]
            if valid:
                accepted.append(z)
        lower, upper = ((h-(k+2)//4,h-1) if k%2 == 0 else
                        (3*h-1,13*h//4-(k+11)//4))
        assert accepted == list(range(lower,upper+1))
        records.append({'exponent':k,'base':b,'accepted_interval':[lower,upper],
                        'accepted_digits':accepted,'checked_digits':b})
    return records
