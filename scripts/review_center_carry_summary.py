"""Independent integer controls and an all-radius temporal counterexample."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.center_carry_summary import exterior_q, summary_from_digits

NOTE = 'docs/center-carry-summary-review.md'
SCRIPT = 'scripts/review_center_carry_summary.py'
REPORT = 'results/center_carry_summary_review.json'
AUTHOR_FILES = ('docs/center-carry-summary.md', 'lychrelf/center_carry_summary.py',
                'tests/test_center_carry_summary.py')


def integer(word, base):
    return sum(digit*base**i for i, digit in enumerate(word))


def digits(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return tuple(result)


def reverse(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def interface(word, base):
    width = len(word)
    modulus = base**width
    source = integer(word, base)
    first_zero = source+reverse(source, width, base)
    result = []
    for alpha in (0, 1):
        epsilon, first = divmod(first_zero+alpha, modulus)
        second = first+reverse(first, width, base)
        result.extend((epsilon, second//modulus, (second+1)//modulus))
    return tuple(result)


def Q(word, base):
    width = len(word)
    source = integer(word, base)
    first = source+reverse(source, width, base)
    if first >= base**width:
        return None
    return digits(first+reverse(first, width, base)+1, width+1, base)


def check_cut(word, radius, base):
    pairs = tuple(word[j]+word[-1-j] for j in range(radius))
    center = word[radius:len(word)-radius]
    expected_interface = interface(center, base)
    assert summary_from_digits(center, base) == expected_interface
    result = exterior_q(pairs, expected_interface, base)
    actual = Q(word, base)
    assert result.defined == (actual is not None)
    assert result.first_carry == int(actual is None)
    if actual is None:
        assert result.output_pairs is None and result.final_carry is None
    else:
        assert result.output_pairs == tuple(actual[j]+actual[-1-j] for j in range(radius))
        assert result.low_digits == actual[:radius]
        assert result.high_digits == tuple(actual[len(word)-1-j] for j in range(radius))
        assert result.final_carry == actual[-1]
    return actual is not None


def complete_controls():
    word_count = cut_count = 0
    defined_cuts = Counter()
    for base in (2, 3, 4, 7):
        for width in range(6):
            for word in product(range(base), repeat=width):
                assert summary_from_digits(word, base) == interface(word, base)
                word_count += 1
                for radius in range(width//2+1):
                    defined_cuts[check_cut(word, radius, base)] += 1
                    cut_count += 1
    long_count = 0
    for base in (19, 35, 147, 515):
        for radius in (1, 2, 5, 16, 64):
            for center in ((), (0,), (base//2,), (base-1,), (1, base-1, 0)):
                for pair in (0, base//2, base-1, base, 2*base-2):
                    low = min(pair, base-1)
                    high = pair-low
                    word = (low,)*radius+center+(high,)*radius
                    assert summary_from_digits(word, base) == interface(word, base)
                    check_cut(word, radius, base)
                    long_count += 1
    return dict(bases=[2, 3, 4, 7], widths_inclusive=[0, 5],
                complete_words=word_count, every_cut_checks=cut_count,
                defined_cut_checks=defined_cuts[True], undefined_cut_checks=defined_cuts[False],
                additional_large_base_long_window_cases=long_count,
                maximum_additional_radius=64,
                reference='whole integers, fixed-width reversal, integer division')


def temporal_obstruction_controls():
    cases = 0
    parameters = [(t, p) for t in range(1, 65) for p in range(1, 9)]
    parameters += [(t, p) for t in (10**6, 10**18, 10**30) for p in (1, 2, 5, 16, 64)]
    for t, p in parameters:
        base, A = 16*t+3, 8*t+2
        outcomes = []
        for center in (0, 2*t):
            assert interface((center,), base) == (0,)*6
            source = (0,)*p+(center,)+(A,)*p
            actual = Q(source, base)
            expected = (2,)*p+(4*center+1, 1)+(2,)*(p-1)+(1,)
            assert actual == expected
            prediction = exterior_q((A,)*p, (0,)*6, base)
            assert prediction.defined
            assert prediction.output_pairs == (3,)+(4,)*(p-1)
            assert prediction.low_digits == (2,)*p
            assert prediction.high_digits == (2,)*(p-1)+(1,)
            assert prediction.final_carry == 1
            remaining = actual[p:len(actual)-p]
            assert remaining == (4*center+1, 1)
            outcomes.append(interface(remaining, base))
            assert summary_from_digits(remaining, base) == outcomes[-1]
            cases += 1
        assert outcomes == [(0,)*6, (0, 1, 1, 0, 1, 1)]
    return dict(parameter_pairs=len(parameters), literal_input_words=cases,
                complete_t_range=[1, 64], complete_radius_range=[1, 8],
                large_t_values=[10**6, 10**18, 10**30], extra_radii=[1, 2, 5, 16, 64],
                common_input_center_interface=[0]*6,
                differing_output_center_interfaces=[[0]*6, [0, 1, 1, 0, 1, 1]],
                proof_scope='all integers t>=1 and every radius p>=1')


def main():
    report = dict(status='independent_spatial_API_review_and_temporal_obstruction_passed',
                  spatial_controls=complete_controls(),
                  temporal_counterexample=temporal_obstruction_controls(),
                  stationary_retention_iff_review=dict(
                      status='written_mathematical_and_source_audit_passed',
                      premise='frozen carry-strength stationary buffer lemma',
                      actual_inner_second_carry_before_Delta_zero='delta, not assumed d',
                      sign_obstruction_valid_for='all b>=3; positive odd roots have b>=5',
                      all_p_pairs_retained_iff='epsilon_a=c and, only when U*=b-1, eta_a,d=e',
                      broad_stationary_phase_checker_replayed=False),
                  finite_summary_classifier_replayed=False,
                  historical_producers_replayed=False,
                  source_sha256={name: sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in (NOTE, SCRIPT)+AUTHOR_FILES})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
