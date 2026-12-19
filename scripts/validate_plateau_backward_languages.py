"""Independent inverse-language replay and literal column controls."""
from collections import deque
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


def columns(digits, base, carry):
    out = []
    for low, high in zip(digits, reversed(digits)):
        total = low+high+carry
        out.append(total % base)
        carry = total//base
    return out, carry


def digits_of(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def word_of(digits, base):
    return [digits[i]+digits[-1-i] for i in range(len(digits)//2)]+[
        2*base+digits[len(digits)//2] if len(digits) % 2 else 2*base-1]


def contains(dfa, word):
    q = dfa['start']
    for symbol in word:
        if q < 0:
            return False
        q = dfa['rows'][q][symbol]
    return q in dfa['accepting']


def inverse_nfa(target, base, operation, alpha):
    """Solve inward carries from candidate high output digits."""
    rows, labels, indices = [[set() for _ in range(3*base)]], [], {}
    grows = operation == 'F'
    def add(label):
        if label not in indices:
            indices[label] = len(rows)
            labels.append(label)
            rows.append([set() for _ in range(3*base)])
        return indices[label]
    starts = frozenset(add((target['start'], alpha, high, high if grows else 0))
                       for high in ((0, 1) if grows else (0,)))
    for q, low_carry, high_carry, pending in labels:
        row = rows[indices[q, low_carry, high_carry, pending]]
        for pair in range(2*base-1):
            total = pair+low_carry
            lo = max(0, pair-base*high_carry)
            hi = min(base-1, pair+1-base*high_carry)
            for high_digit in range(lo, hi+1):
                inward = high_digit+base*high_carry-pair
                assert inward in (0, 1)
                out_sum = total % base+(pending if grows else high_digit)
                following = target['rows'][q][out_sum]
                if following >= 0:
                    row[pair].add(add((following, total//base, inward,
                                      high_digit if grows else 0)))
        for symbol, center in [(2*base-1, [])]+[(2*base+x, [x]) for x in range(base)]:
            output, carry = columns(center, base, low_carry)
            if carry != high_carry:
                continue
            if grows:
                output.append(pending)
            state = q
            for letter in word_of(output, base):
                state = target['rows'][state][letter]
                if state < 0:
                    break
            if state in target['accepting']:
                row[symbol].add(0)
    return rows, starts


def equivalent(target, claimed, base, operation, alpha, expected_counts=None):
    assert operation in ('Z', 'F') and alpha in (0, 1)
    rows, starts = inverse_nfa(target, base, operation, alpha)
    assert all(len(row) == 3*base for row in claimed['rows'])
    assert all(-1 <= value < len(claimed['rows']) for row in claimed['rows'] for value in row)
    assert set(claimed['accepting']) <= set(range(len(claimed['rows'])))
    first = starts, claimed['start']
    queue, seen, subsets = deque([first]), {first}, set()
    while queue:
        subset, state = queue.popleft()
        if subset:
            subsets.add(subset)
        assert (0 in subset) == (state in claimed['accepting']), 'inverse language mismatch'
        for symbol in range(3*base):
            targets = frozenset(t for q in subset for t in rows[q][symbol])
            following = claimed['rows'][state][symbol] if state >= 0 else -1
            pair = targets, following
            if pair not in seen:
                seen.add(pair)
                queue.append(pair)
    result = {'nfa': len(rows), 'subset': len(subsets), 'reduced': len(claimed['rows'])}
    if expected_counts is not None:
        assert result == expected_counts
    return {**result, 'equivalence_product_states': len(seen)}


def boundary_check(row):
    b, depth = row['base'], row['depth']
    inputs = [digits_of(*entry, b) for entry in row['inputs']]
    t = b//2
    assert inputs == [[t-1]+[b-1]*depth+[x]+[0]*(depth+1)
                      for x in (0, (b+1)//2)]
    outcomes = []
    for digits in inputs:
        intermediate, carry = columns(digits, b, 1)
        assert carry == 0
        output, carry = columns(intermediate, b, 0)
        output.append(carry)
        _, exits = columns(output, b, 1)
        outcomes.append(bool(exits))
    assert outcomes == row['exits_after_one'] == [b % 2 == 0, b % 2 == 1]
    return 6


def validate(data):
    assert data['schema'] == 'plateau-backward-languages-v1'
    assert data['state_cap'] == 20000
    assert data['all_base_six_state_detector_proved']
    assert data['no_finite_boundary_decides_next_exit_proved']
    assert not data['infinite_plateau_asserted'] and not data['new_ordinary_lychrel_asserted']
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest
    assert [item['base'] for item in data['bases']] == [3, 4, 5, 6, 10, 14, 26, 1634]
    results, direct, witnesses = [], 0, 0
    for item in data['bases']:
        base = item['base']
        # All-base correctness is proved by the residual table in the note.
        # Complete generic inverse replay supplements it in these seven bases.
        if base != 1634:
            equivalent(item['exit_language'], item['six_state_detector'], base, 'F', 0)
        previous = item['six_state_detector']
        replay = []
        for i, stage in enumerate(item['stages']):
            assert stage['operation'] == ('Z' if i % 2 == 0 else 'F')
            assert stage['alpha'] == (1 if i % 2 == 0 else 0)
            assert stage['delay'] == (i+1)//2+1
            replay.append(equivalent(previous, stage['automaton'], base,
                                     stage['operation'], stage['alpha'], stage['counts']))
            previous = stage['automaton']
            if stage['operation'] == 'Z':
                digits = digits_of(*stage['witness'], base)
                assert word_of(digits, base) == stage['shortest_encoding']
                for _ in range(stage['delay']):
                    h, carry = columns(digits, base, 1)
                    assert carry == 0
                    digits, carry = columns(h, base, 0)
                    digits.append(carry)
                assert columns(digits, base, 1)[1] == 1
                witnesses += 1
        assert len(replay) == (1 if base == 1634 else 5)
        max_width = 4 if base <= 10 else 2 if base <= 26 else 1
        for width in range(max_width+1):
            for value in range(base**width):
                digits = digits_of(value, width, base)
                word = word_of(digits, base)
                assert contains(item['exit_language'], word) == bool(columns(digits, base, 1)[1])
                out, carry = columns(digits, base, 0)
                out.append(carry)
                assert contains(item['six_state_detector'], word) == bool(columns(out, base, 1)[1])
                first_exit, current = None, digits
                for delay in range(4):
                    h, carry = columns(current, base, 1)
                    if carry:
                        first_exit = delay
                        break
                    current, carry = columns(h, base, 0)
                    current.append(carry)
                for stage in item['stages'][::2]:
                    assert contains(stage['automaton'], word) == (first_exit == stage['delay'])
                direct += 1
        results.append({'base': base, 'stages': replay})
    assert len(data['boundary_controls']) == 40
    for row in data['boundary_controls']:
        boundary_check(row)
    return {'status': 'independent_plateau_backward_validation_passed',
            'all_base_six_state_detector_proved': True,
            'no_finite_boundary_decides_next_exit_proved': True,
            'proof_scope': 'All-base quantifiers follow from the documented residual configurations and algebraic family, with finite complete-language and arithmetic controls here.',
            'stage_equivalence_checks': sum(len(row['stages']) for row in results),
            'direct_inputs': direct, 'first_exit_witnesses': witnesses,
            'boundary_pairs': 40, 'bases': results,
            'infinite_plateau_asserted': False}


def main():
    path = 'results/plateau_backward_languages_certificate.json.gz'
    data = json.loads(gzip.decompress((ROOT/path).read_bytes()))
    report = validate(data)
    report['certificate'] = path
    report['certificate_sha256'] = sha256((ROOT/path).read_bytes()).hexdigest()
    source = 'scripts/validate_plateau_backward_languages.py'
    report['source_hashes'] = {source: sha256((ROOT/source).read_bytes()).hexdigest()}
    (ROOT/'results/plateau_backward_languages_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'bases'}))


if __name__ == '__main__':
    main()
