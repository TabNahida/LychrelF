"""Check the exact stationary last-pair predicate against spatial and integer Q."""
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import positive_odd_base, q_step, root_cycle
from lychrelf.center_carry_summary import (
    digit_summary, empty_summary, exterior_q, summary_from_digits, wrap_summary,
)


def witnesses(base):
    result = {empty_summary(): ()}
    for digit in range(base):
        result.setdefault(digit_summary(digit, base), (digit,))
    pending = list(result)
    for table in pending:
        center = result[table]
        for a in range(2*base-1):
            wrapped = wrap_summary(a, table, base)
            if wrapped not in result:
                low = min(a, base-1)
                result[wrapped] = (low,)+center+(a-low,)
                pending.append(wrapped)
    return result


def retained(table, cut, second_sum, base):
    alpha, first_high, beta, second_high, _ = cut
    return (table[3*alpha] == first_high and
            (second_sum != base-1 or table[3*alpha+1+beta] == second_high))


def value_of(digits, base):
    value = 0
    for digit in reversed(digits):
        value = value*base+digit
    return value


def digits_of(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def main():
    bases = sorted({b for b in range(5, 302, 2) if positive_odd_base(b)} |
                   {147, 515, 2211, 2291, 2691, 2963, 3507})
    rows, checks, critical_checks, integer_checks = [], 0, 0, 0
    for base in bases:
        walk = root_cycle(base)
        word = tuple(row['input_symbol'] for row in walk)
        tables = witnesses(base)
        assert len(tables) == (12 if base % 4 == 1 else 16)
        critical = [p for p in range(1, len(word)+1) if walk[p-1]['second_sum'] == base-1]
        ordinary_count, critical_count = 0, 0
        for p in range(1, len(word)+1):
            prefix = word[:p]
            cut = walk[p % len(word)]['state']
            second_sum = walk[p-1]['second_sum']
            for table in tables:
                result = exterior_q(prefix, table, base)
                assert result.defined
                assert result.output_pairs[:-1] == prefix[:-1]
                expected = retained(table, cut, second_sum, base)
                assert (result.output_pairs == prefix) == expected, (base,p,table)
                checks += 1
                if second_sum == base-1:
                    critical_checks += 1
                    critical_count += 1
                else:
                    ordinary_count += 1
        if base in (5, 9, 19, 147, 515, 2291):
            lengths = sorted({1, 2, len(word), len(word)+1, 2*len(word)} | set(critical))
            for p in lengths:
                prefix = tuple(word[j % len(word)] for j in range(p))
                low = tuple(min(a, base-1) for a in prefix)
                high = tuple(a-d for a, d in zip(prefix, low))
                cut = walk[p % len(word)]['state']
                second_sum = walk[(p-1) % len(word)]['second_sum']
                for table, center in tables.items():
                    assert summary_from_digits(center, base) == table
                    source = low+center+high[::-1]
                    image = q_step(value_of(source, base), len(source), base)
                    assert image is not None
                    digits = digits_of(*image, base)
                    actual = tuple(digits[j]+digits[-1-j] for j in range(p))
                    assert actual == exterior_q(prefix, table, base).output_pairs
                    assert (actual == prefix) == retained(table, cut, second_sum, base)
                    integer_checks += 1
        rows.append({'base':base, 'root_pairs':len(word), 'realizable_tables':len(tables),
                     'critical_cuts':critical, 'ordinary_checks':ordinary_count,
                     'critical_checks':critical_count})
    sources = ('lychrelf/center_carry_summary.py', 'lychrelf/auxiliary_stationary_rays.py',
               'scripts/verify_stationary_carry_boundary.py', 'docs/center-carry-summary.md')
    result = {
        'status':'stationary_boundary_predicate_matches_exact_exterior_and_integer_Q',
        'sources':{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'bases':rows, 'base_count':len(bases), 'all_phase_table_checks':checks,
        'critical_phase_table_checks':critical_checks,
        'independent_complete_integer_words':integer_checks,
        'universal_scope_comes_from_written_carry_proof':True,
        'one_pair_buffer_theorem_counted_as_new':False,
        'temporal_summary_closure_asserted':False,
        'return_horizon_exclusion_proved':False,
    }
    path = ROOT/'results/stationary_carry_boundary.json'
    path.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k not in ('sources','bases')}))


if __name__ == '__main__':
    main()
