"""Independently reconstruct the actual fifth entry and every raw carry boundary.

Neither the author producer nor its validator is imported or run. The source
is read from the compact recipe, and additions use carry propagate/generate
classification before deriving the output digits from the column equation.
"""
from hashlib import sha256
from pathlib import Path
import copy
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
CERTIFICATE = 'results/odd_valuation_three_actual_fifth_entry_certificate.json'
VALIDATION = 'results/odd_valuation_three_actual_fifth_entry_validation.json'
OLD = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
SCRIPT = 'scripts/review_odd_valuation_three_actual_fifth_entry.py'
NOTE = 'docs/odd-valuation-three-actual-fifth-entry-review.md'
REPORT = 'results/odd_valuation_three_actual_fifth_entry_review.json'
B, M, N, L, R = 224691, 112345, 449389, 74154, 74130


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def commitment(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2346
    assert len(set(saved['inherited_non_overview_files_sha256']) |
               set(saved['new_files_sha256'])) == 2331


def stationary():
    """Recover ordinary states from sharp pending ranges, not modular decoding."""
    raw, symbols, orbit, visited = [], [], [], set()
    current, coordinate = (0, 0, 1), 2*M+7
    while current not in visited:
        visited.add(current)
        c, d, k = current
        raw.append((c, d, 1-c, 1-d, k))
        assert coordinate == (k+(B+3)*c+2*d-B-2) % N
        orbit.append(coordinate)
        possible = []
        for D in (0, 1):
            next_k = B*(1+d)-2*k-1+c-2*D
            low = 2 if (d, D) == (1, 0) else M if D else 0
            high = 2*M-2 if (d, D) == (0, 1) else 2*M if D else M
            if low <= next_k <= high:
                possible.append((d, D, next_k))
        assert len(possible) == 1
        target = possible[0]
        symbols.append(B*(1+d)-k-1-target[1])
        current = target
        coordinate = -2*coordinate % N
    assert current == (0, 0, 1) and coordinate == 2*M+7
    assert len(raw) == len(set(orbit)) == L
    assert not set(orbit) & {M+2, 3*M+7}
    assert [j for j, state in enumerate(raw) if state[0] == state[1] and state[4] == M] == [74133]
    return raw+[raw[0]], symbols, orbit


def source_from_recipe(recipe, stationary_word):
    assert recipe['default_radial_word'] == 'stationary root S'
    assert recipe['low_digit_rule'] == 'floor(radial_sum/2)'
    assert recipe['high_digit_rule'] == 'radial_sum-floor(radial_sum/2)'
    radial = stationary_word[:]
    override = recipe['radial_overrides']
    assert [index for index, _ in override] == list(range(R-1, L))
    for index, symbol in override:
        assert 0 <= symbol <= 2*B-2 and symbol != radial[index]
        radial[index] = symbol
    assert commitment(radial) == recipe['source_radial_sha256']
    word = [0]*(2*L)
    for index, symbol in enumerate(radial):
        low = symbol//2
        word[index], word[2*L-1-index] = low, symbol-low
    assert len(word) == 148308 and word[-1] == 112344
    assert all(0 <= digit < B for digit in word)
    return word


def add_using_carry_class(word, incoming):
    """A sum below b-1 kills a carry, b-1 propagates it, and >=b generates it."""
    carry, result = [incoming], []
    for j in range(len(word)):
        pair = word[j]+word[-1-j]
        next_carry = int(pair >= B or pair == B-1 and carry[-1] == 1)
        digit = pair+carry[-1]-B*next_carry
        assert 0 <= digit < B
        result.append(digit)
        carry.append(next_carry)
    return result, carry


def whole_center(center, row):
    """Independent fixed-width integer arithmetic for the small centers."""
    a, d, e, f, pending = row
    width, power = len(center), B**len(center)
    def number(ds):
        return sum(value*B**j for j, value in enumerate(ds))
    def digits(value):
        result = []
        for _ in range(width):
            value, digit = divmod(value, B)
            result.append(digit)
        assert value == 0
        return result
    high1, first = divmod(number(center)+number(center[::-1])+a, power)
    first_digits = digits(first)
    high2, second = divmod(first+number(first_digits[::-1])+e, power)
    return None if high1 != d or high2 != f else digits(second)+[pending]


def gates(old, certificate):
    counts = [448, 0, 0, 0, 0]
    accepted = []
    for stack in old['fourth_product']['layers'][-1]:
        center, trace = [], [[]]
        for step in range(4):
            center = whole_center(center, stack[3-step])
            if center is None:
                break
            counts[step+1] += 1
            trace.append(center)
        if center is None:
            continue
        for F in (0, 1):
            target = whole_center(center, (0, 0, 1, F, F))
            if target is not None:
                accepted.append(dict(terminal_stack=stack, center_trace=trace+[target],
                                     P1_to_S_terminal_row=[0, 0, 1, F, F]))
    assert counts == [448, 112, 32, 16, 2] == certificate['complete_terminal_gate_counts']
    assert accepted == certificate['accepted_local_terminal_stacks']
    return counts, accepted


def last_column(old, certificate):
    target = certificate['modified_frozen_witness_terminal_stack']
    original = old['fourth_product']['witness_path'][-1]
    changed = copy.deepcopy(original)
    for row in (0, 2):
        changed[row][3] += 1
        changed[row][4] += 1
    assert changed == target
    wanted, records = M, []
    for before, after, symbol in zip(old['fourth_product']['witness_path'][-2], target,
                                    old['fourth_product']['witness_inputs'][-1]):
        a, d, e, f, pending = before
        A, D, E, F, following = after
        u, v = symbol+a-B*A, symbol+D-B*d
        low = u+v+e-B*E
        assert following == u+v+F-B*f
        assert low+pending == wanted
        assert all(0 <= digit < B for digit in (pending, u, v, low, following))
        records.append(dict(source=before, target=after, input=symbol, output=wanted,
                            first_digits=[u, v], second_low=low))
        wanted = symbol
    return records


def literal_review(certificate, old, raw, S):
    word = source_from_recipe(certificate['source_definition'], S)
    selected = certificate['modified_frozen_witness_terminal_stack']
    overrides = {entry['index']: tuple(entry['state']) for entry in old['prefix']['outer_boundary_overrides']}
    mismatch_counts, states, maps, boundary_count = [], [], [], 0
    for time in range(6):
        radial = [word[j]+word[-1-j] for j in range(L)]
        differences = [[j, value, S[j]] for j, value in enumerate(radial) if value != S[j]]
        mismatch_counts.append(len(differences))
        state = dict(time=time, retained_width=len(word), digits_low_first_sha256=commitment(word),
            radial_prefix_sha256=commitment(radial), center_digits_low_first=word[L:len(word)-L],
            has_S_prefix=not differences, leading_digit=word[-1])
        assert state == certificate['literal_states'][time]
        states.append(dict(**state, mismatch_count=len(differences),
                           first_mismatch=differences[0] if differences else None))
        if time == 4:
            expected = S[:]
            expected[74132] -= M
            expected[74133] -= M
            assert radial == expected
        if time == 5:
            break
        width = len(word)
        first, carry1 = add_using_carry_class(word, 0)
        assert carry1[-1] == 0
        second, carry2 = add_using_carry_class(first, 1)
        output = second+[carry2[-1]]
        actual = dict(map=time+1, source_width=width, first_overflow=carry1[-1],
            second_overflow=carry2[-1], first_sum_sha256=commitment(first),
            digit_addition_columns=2*width)
        assert actual == certificate['literal_maps'][time]
        terminal = (carry1[L], carry1[width-L], carry2[L], carry2[width-L], output[width-L])
        expected_terminal = tuple(selected[3-time]) if time < 4 else (0, 0, 1, 0, 0)
        assert terminal == expected_terminal
        assert whole_center(word[L:width-L], terminal) == output[L:len(output)-L]
        if time < 4:
            for boundary in range(L+1):
                actual_raw = (carry1[boundary], carry1[width-boundary], carry2[boundary],
                              carry2[width-boundary], output[width-boundary])
                if boundary == L:
                    expected_raw = expected_terminal
                elif boundary >= R:
                    expected_raw = tuple(old['fourth_product']['witness_path'][boundary-R][3-time])
                elif time == 0:
                    expected_raw = overrides.get(boundary, raw[boundary])
                else:
                    expected_raw = raw[boundary]
                assert actual_raw == expected_raw, (time, boundary)
                boundary_count += 1
        maps.append(dict(**actual, first_carry_word_sha256=commitment(carry1),
            second_carry_word_sha256=commitment(carry2), actual_terminal_row=terminal,
            first_center_digits=first[L:width-L], first_center_carries=carry1[L:width-L+1],
            second_center_digits=second[L:width-L], second_center_carries=carry2[L:width-L+1],
            target_center_digits=output[L:len(output)-L]))
        word = output
    assert mismatch_counts == [25, 23, 23, 21, 2, 0]
    assert sum(record['digit_addition_columns'] for record in maps) == 1483100
    assert boundary_count == 4*(L+1) == 296620
    return states, maps, boundary_count


def main():
    preservation()
    certificate = json.loads((ROOT/CERTIFICATE).read_text())
    validation = json.loads((ROOT/VALIDATION).read_text())
    old = json.loads(gzip.decompress((ROOT/OLD).read_bytes()))
    assert validation['certificate_sha256'] == digest(CERTIFICATE)
    assert certificate['actual_first_entry_time'] == 5
    assert certificate['conditional_bound_five_sharp_for_actual_Q'] is True
    assert certificate['shorter_initial_width_excluded_by_this_package'] is False
    assert certificate['new_ordinary_lychrel_construction_asserted'] is False
    for record in (certificate, validation, old):
        for name, checksum in record['source_sha256'].items():
            assert digest(name) == checksum, name
    raw, S, orbit = stationary()
    assert commitment(orbit) == old['orbit_sha256']
    counts, accepted = gates(old, certificate)
    changed_edges = last_column(old, certificate)
    states, maps, boundary_count = literal_review(certificate, old, raw, S)
    # Short negative controls check the numerical mechanisms without replaying
    # the complete trajectory for each intentionally altered certificate.
    center = accepted[0]['center_trace'][1]
    assert whole_center(center, (1, 1, 0, 0, 112235)) is None
    assert whole_center(center, (1, 1, 0, 1, 112236)) == [166577, 112236]
    center = accepted[0]['center_trace'][3]
    assert whole_center(center, (1, 0, 0, 0, 1)) is None
    assert whole_center(center, (1, 0, 0, 1, 2)) == [104122, 208290, 104123, 2]
    altered = copy.deepcopy(certificate['source_definition'])
    altered['radial_overrides'][0][1] += 1
    try:
        source_from_recipe(altered, S)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted altered source recipe')
    source_names = (BASELINE, CERTIFICATE, VALIDATION, OLD, NOTE, SCRIPT,
        'docs/odd-valuation-three-actual-fifth-entry.md',
        'scripts/certify_odd_valuation_three_actual_fifth_entry.py',
        'scripts/validate_odd_valuation_three_actual_fifth_entry.py',
        'docs/odd-valuation-three-exceptional-depth-review.md',
        'results/odd_valuation_three_exceptional_depth_review.json',
        'docs/odd-valuation-three-five-row-research-continuation.md',
        'scripts/validate_binary_guarded_returns.py')
    result = dict(status='actual_fifth_entry_independent_mathematical_and_full_carry_review_passed',
        blocking_findings=[], baseline=BASELINE, baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2346, preserved_unique_non_overview_paths=2331,
        certificate=CERTIFICATE, certificate_sha256=digest(CERTIFICATE),
        producer_or_author_validator_imported=False, producer_or_author_validator_rerun=False,
        independently_reconstructed_reference_pairs=L, independent_complete_literal_maps=5,
        independent_full_digit_words=6, independent_addition_digit_columns=1483100,
        all_modified_witness_raw_boundary_states_compared=boundary_count,
        center_gate_counts=counts, accepted_terminal_paths=accepted,
        modified_last_column_forward_checks=changed_edges,
        literal_states=states, literal_maps_with_center_carry_traces=maps,
        actual_first_entry_time=5, initial_retained_and_canonical_width=148308,
        initial_source_leading_digit=112344, stationary_mismatch_counts=[25, 23, 23, 21, 2, 0],
        actual_Q_conditional_bound_five_sharp=True,
        fixed_source_recipe_determines_one_finite_integer=True,
        minimum_width_claim_requires_separate_short_boundary_exclusions=True,
        separate_all_width_growth_theorem_reviewed_here=False,
        negative_controls=['old_row_three_high_second_carry_fails',
                           'old_row_one_high_second_carry_fails', 'changed_source_recipe_rejected'],
        infinite_Q_orbit_asserted=False, ordinary_lychrel_construction_asserted=False,
        historical_full_products_or_test_suites_rerun=False, proof_assistant_formalization_asserted=False,
        source_sha256={name: digest(name) for name in source_names})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], first_entry=5, addition_columns=1483100,
                         raw_boundary_states=boundary_count, report_sha256=digest(REPORT))))


if __name__ == '__main__':
    main()
