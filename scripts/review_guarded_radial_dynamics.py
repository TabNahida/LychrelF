"""Independent integer-arithmetic controls for the guarded radial rule."""
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.guarded_radial_dynamics import guarded_radial_iterate, guarded_radial_step

NOTE = 'docs/guarded-radial-dynamics-review.md'
SCRIPT = 'scripts/review_guarded_radial_dynamics.py'
REPORT = 'results/guarded_radial_dynamics_review.json'
AUTHOR_FILES = ('docs/guarded-radial-dynamics.md',
                'lychrelf/guarded_radial_dynamics.py',
                'tests/test_guarded_radial_dynamics.py')


def from_digits(word, base):
    return sum(digit*base**i for i, digit in enumerate(word))


def reverse(value, width, base):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, base)
        result = base*result+digit
    assert value == 0
    return result


def literal(value, width, base):
    first = value+reverse(value, width, base)
    if first >= base**width:
        return None, first
    return first+reverse(first, width, base)+1, first


def radial(value, width, count, base):
    assert width >= 2*count
    return tuple((value//base**j) % base+(value//base**(width-1-j)) % base
                 for j in range(count))


def realizations(pairs, base):
    low = tuple(min(a, base-1) for a in pairs)
    high = tuple(a-d for a, d in zip(pairs, low))
    centers = ((), (0,), (base-1,), (0, base-1), (base-1, 0), (base-1,)*4)
    return {left+center+right[::-1] for left, right in ((low, high), (high, low))
            for center in centers}


def one_step_controls():
    prefix_status = Counter()
    literal_status = Counter()
    unknown_defined = unknown_undefined = 0
    for base in (2, 3, 4, 5, 7, 11):
        for pairs in product(range(2*base-1), repeat=3):
            result = guarded_radial_step(pairs, base)
            prefix_status[result.status] += 1
            for word in realizations(pairs, base):
                width = len(word)
                x = from_digits(word, base)
                assert radial(x, width, 3, base) == pairs
                actual, first = literal(x, width, base)
                literal_status[result.status] += 1
                if result.status == 'first_sum_overflow':
                    assert actual is None
                elif result.status == 'certified':
                    assert actual is not None
                    assert result.first_addition_sums == radial(first, width, 2, base)
                    assert result.output == radial(actual, width+1, 2, base)
                else:
                    assert result.status == 'needs_interior'
                    unknown_defined += actual is not None
                    unknown_undefined += actual is None
    assert unknown_defined and unknown_undefined
    return dict(bases=[2, 3, 4, 5, 7, 11], all_three_pair_prefixes=sum(prefix_status.values()),
                prefix_status_counts=dict(prefix_status),
                distinct_constructed_retained_words=sum(literal_status.values()),
                literal_status_counts=dict(literal_status),
                uncertified_but_defined_words=unknown_defined,
                uncertified_and_undefined_words=unknown_undefined,
                interior_widths=[0, 1, 2, 4], exterior_splits='two opposite extreme splits')


def cone_controls():
    cases = fully_certified = stopped_unknown = stopped_overflow = 0
    certified_steps = Counter()
    settings = [(base, tuple(range(2*base-1)), 4, 2) for base in (2, 3, 5)]
    settings.append((11, (0, 1, 2, 9, 11, 12, 20), 5, 3))
    for base, alphabet, radius, steps in settings:
        for pairs in product(alphabet, repeat=radius):
            low = [min(a, base-1) for a in pairs]
            high = [a-d for a, d in zip(pairs, low)]
            for center in ([], [base-1, 0, base-1]):
                word = low+center+high[::-1]
                x, width, known = from_digits(word, base), len(word), pairs
                final, records = guarded_radial_iterate(pairs, base, steps)
                for record in records:
                    actual, first = literal(x, width, base)
                    if record.status == 'certified':
                        assert actual is not None
                        x, width = actual, width+1
                        known = record.output
                        assert known == radial(x, width, len(known), base)
                        certified_steps[base] += 1
                    elif record.status == 'first_sum_overflow':
                        assert actual is None
                        stopped_overflow += 1
                        break
                    else:
                        assert record.status == 'needs_interior'
                        stopped_unknown += 1
                        break
                assert final == known
                assert final == radial(x, width, len(final), base)
                if all(record.status == 'certified' for record in records):
                    assert len(records) == steps
                    assert len(final) == radius-steps
                    fully_certified += 1
                cases += 1
    assert fully_certified and certified_steps[11]
    return dict(constructed_temporal_cones=cases, fully_certified_cones=fully_certified,
                stopped_unknown=stopped_unknown, stopped_first_overflow=stopped_overflow,
                certified_literal_step_counts=dict(certified_steps),
                maximum_requested_steps=3,
                unknown_returns_last_certified_prefix=True)


def main():
    report = dict(status='independent_mathematical_source_and_integer_controls_passed',
                  one_step=one_step_controls(), multiple_steps=cone_controls(),
                  all_parameter_claim_basis='written carry proof, supported by bounded controls',
                  guards_claimed_necessary=False, unknown_claimed_undefined=False,
                  historical_producers_replayed=False,
                  source_sha256={name: sha256((ROOT/name).read_bytes()).hexdigest()
                                 for name in (NOTE, SCRIPT)+AUTHOR_FILES})
    (ROOT/REPORT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
