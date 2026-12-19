"""Construct an actual five-map first entry at width2L in base224691."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import integer_columns

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
OLD = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
NOTE = 'docs/odd-valuation-three-actual-fifth-entry.md'
SCRIPT = 'scripts/certify_odd_valuation_three_actual_fifth_entry.py'
REPORT = 'results/odd_valuation_three_actual_fifth_entry_certificate.json'
B, M, N, L, R = 224691, 112345, 449389, 74154, 74130


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def checksum(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def reference():
    current, orbit, seen = 2*M+7, [], set()
    while current not in seen:
        seen.add(current)
        orbit.append(current)
        current = -2*current % N
    assert current == orbit[0] and len(orbit) == L
    assert not set(orbit) & {M+2, 3*M+7}
    assert [j for j, w in enumerate(orbit) if w in (M+3, 3*M+6)] == [74133]
    def raw(w):
        if 1 <= w <= M+1:
            return (1, 0, 0, 1, w-1)
        if M+3 <= w <= 2*M+3:
            return (1, 1, 0, 0, w-3)
        if 2*M+6 <= w <= 3*M+6:
            return (0, 0, 1, 1, w-2*M-6)
        if 3*M+8 <= w <= 4*M+8:
            return (0, 1, 1, 0, w-2*M-8)
        raise AssertionError(('nonordinary', w))
    rows = [raw(w) for w in orbit]
    S = [B*(1+row[1])-row[4]-1-target[1]
         for row, target in zip(rows, rows[1:]+rows[:1])]
    return rows, S, orbit


def add(ds, carry):
    output = []
    for low, high in zip(ds, reversed(ds)):
        carry, digit = divmod(low+high+carry, B)
        output.append(digit)
    return output, carry


def center_map(ds, row):
    a, d, e, f, pending = row
    first, carry = add(ds, a)
    if carry != d:
        return None
    second, carry = add(first, e)
    if carry != f:
        return None
    return second+[pending]


def gates(old):
    counts = [0]*5
    accepted = []
    for stack in old['fourth_product']['layers'][-1]:
        center, trace, depth = [], [[]], 0
        for row in reversed(stack):
            center = center_map(center, row)
            if center is None:
                break
            trace.append(center)
            depth += 1
        for j in range(depth+1):
            counts[j] += 1
        if depth == 4:
            for F in (0, 1):
                final = center_map(center, [0, 0, 1, F, F])
                if final is not None:
                    accepted.append({'terminal_stack': stack,
                        'center_trace': trace+[final], 'P1_to_S_terminal_row': [0,0,1,F,F]})
    assert counts == [448, 112, 32, 16, 2] and len(accepted) == 2
    return counts, accepted


def source_word(old, S):
    radial = S[:]
    radial[R-1] = 7021
    for j, inputs in enumerate(old['fourth_product']['witness_inputs']):
        radial[R+j] = inputs[-1]
    assert len(radial) == L and all(0 <= x <= 2*B-2 for x in radial)
    ds = [0]*(2*L)
    for j, x in enumerate(radial):
        ds[j], ds[-1-j] = x//2, x-x//2
    assert all(0 <= x < B for x in ds) and ds[-1] == 112344 > 0
    return radial, ds


def literal_trace(old, S, source):
    trace = [source]
    additions = []
    for time in range(5):
        first, overflow = add(trace[-1], 0)
        assert overflow == 0
        second, final = add(first, 1)
        trace.append(second+[final])
        additions.append({'map': time+1, 'source_width': len(first),
                          'first_overflow': overflow, 'second_overflow': final,
                          'first_sum_sha256': checksum(first),
                          'digit_addition_columns': 2*len(first)})
    P1 = S[:]
    P1[74132] -= M
    P1[74133] -= M
    expected = []
    for time in range(4):
        pattern = S[:]
        if time == 0:
            pattern[R-1] = 7021
        for j, inputs in enumerate(old['fourth_product']['witness_inputs']):
            pattern[R+j] = inputs[3-time]
        expected.append(pattern)
    expected += [P1, S]
    centers, records, flags = [], [], []
    for time, (ds, pattern) in enumerate(zip(trace, expected)):
        radial = [ds[j]+ds[-1-j] for j in range(L)]
        assert radial == pattern
        center = ds[L:len(ds)-L]
        centers.append(center)
        flags.append(radial == S)
        records.append({'time': time, 'retained_width': len(ds),
                        'digits_low_first_sha256': checksum(ds),
                        'radial_prefix_sha256': checksum(radial),
                        'center_digits_low_first': center,
                        'has_S_prefix': flags[-1], 'leading_digit': ds[-1]})
    assert flags == [False]*5+[True]
    assert centers == [[], [210162], [166577,112236], [108246,108245,56160],
                       [104122,208290,104123,2], [208250,175445,175445,208249,0]]
    return records, additions, centers


def main():
    assert digest(BASELINE) == BASELINE_SHA
    baseline = json.loads((ROOT/BASELINE).read_text())
    assert preserve(baseline) == 2346
    old = json.loads(gzip.decompress((ROOT/OLD).read_bytes()))
    rows, S, orbit = reference()
    assert checksum(orbit) == old['orbit_sha256']
    counts, accepted = gates(old)
    terminal = [row[:] for row in old['fourth_product']['witness_path'][-1]]
    for index in (0, 2):
        terminal[index][3] += 1
        terminal[index][4] += 1
    assert terminal == accepted[0]['terminal_stack']
    wanted = old['fourth_product']['outputs'][-1]
    for before, after, symbol in zip(old['fourth_product']['witness_path'][-2], terminal,
                                     old['fourth_product']['witness_inputs'][-1]):
        assert (symbol, tuple(after)) in integer_columns(B, tuple(before), wanted)
        wanted = symbol
    radial, source = source_word(old, S)
    records, additions, centers = literal_trace(old, S, source)
    assert centers == accepted[0]['center_trace']
    sources = (BASELINE, NOTE, SCRIPT, OLD,
        'results/odd_valuation_three_exceptional_depth_validation.json',
        'results/odd_valuation_three_exceptional_depth_review.json',
        'docs/odd-valuation-three-exceptional-depth-review.md',
        'docs/odd-valuation-three-five-row-research-continuation.md',
        'scripts/validate_odd_single_critical_depth.py',
        'scripts/validate_binary_guarded_returns.py')
    result = {'status': 'actual_five_map_first_entry_constructed_by_literal_digits',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'base': B, 'm': M, 'N': N, 'L': L, 'initial_retained_width': 2*L,
        'initial_canonical_width_equals_retained_width': True,
        'source_definition': {'default_radial_word': 'stationary root S',
            'radial_overrides': [[j,x] for j,x in enumerate(radial) if x != S[j]],
            'low_digit_rule': 'floor(radial_sum/2)',
            'high_digit_rule': 'radial_sum-floor(radial_sum/2)',
            'source_radial_sha256': checksum(radial)},
        'complete_terminal_gate_counts': counts,
        'accepted_local_terminal_stacks': accepted,
        'modified_frozen_witness_terminal_stack': terminal,
        'last_column_inputs_unchanged': True,
        'literal_states': records, 'literal_maps': additions,
        'literal_addition_digit_columns': sum(x['digit_addition_columns'] for x in additions),
        'actual_first_entry_time': 5,
        'conditional_bound_five_sharp_for_actual_Q': True,
        'shorter_initial_width_excluded_by_this_package': False,
        'new_ordinary_lychrel_construction_asserted': False,
        'inherited_full_prefix_products_rerun': False,
        'separate_mathematical_review_recorded_at_creation': False,
        'source_sha256': {name:digest(name) for name in sources}}
    assert preserve(baseline) == 2346
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({'status':result['status'],'width':2*L,'entry_time':5,
        'addition_columns':result['literal_addition_digit_columns'],
        'source_radial_overrides':len(result['source_definition']['radial_overrides'])}))


if __name__ == '__main__':
    main()
