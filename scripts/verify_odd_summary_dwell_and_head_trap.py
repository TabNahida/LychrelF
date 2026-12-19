"""Independent integer controls for summary dwell and the image head trap."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.center_carry_summary import summary_from_digits

Z = (0, 0, 0, 0, 0, 0)
H = (0, 1, 1, 0, 1, 1)
SCRIPT = 'scripts/verify_odd_summary_dwell_and_head_trap.py'
PAPER = 'docs/odd-summary-dwell-and-head-trap.md'
REPORT = 'results/odd_summary_dwell_and_head_trap.json'


def reverse(x, n, b):
    value = 0
    for _ in range(n):
        x, digit = divmod(x, b)
        value = value*b+digit
    assert x == 0
    return value


def digits(x, n, b):
    out = []
    for _ in range(n):
        x, d = divmod(x, b)
        out.append(d)
    assert not x
    return out


def summary(x, n, b):
    power = b**n
    ans = []
    rev = reverse(x, n, b)
    for alpha in (0, 1):
        carry, v = divmod(x+rev+alpha, power)
        symmetric = v+reverse(v, n, b)
        ans.extend((carry, symmetric//power, (symmetric+1)//power))
    return tuple(ans)


def q(x, n, b):
    v = x+reverse(x, n, b)
    if v >= b**n:
        return None
    return v+reverse(v, n, b)+1, n+1


def head(x, n, b):
    assert n >= 2
    return x % b + x//b**(n-1)


def inward(x, n, b):
    inner = x//b % b**(n-2)
    return (inner+reverse(inner, n-2, b))//b**(n-2)


def profiles(b, n):
    for pairs in product(range(2*b-1), repeat=n//2):
        for middle in (range(b) if n % 2 else (None,)):
            ds = [0]*n
            for j, a in enumerate(pairs):
                ds[j] = min(a, b-1)
                ds[-1-j] = a-ds[j]
            if middle is not None:
                ds[n//2] = middle
            yield sum(d*b**i for i, d in enumerate(ds)), ds


def run_bound(x, n, b, s):
    m = (b-1)//2
    a = head(x, n, b)
    factor = a+1 if s == Z else b-3-a
    cap = m if s == Z else m-2
    assert factor >= 1 and cap >= factor
    r = 0
    while summary(x, n, b) == s:
        assert (1 << r)*factor <= cap
        r += 1
        step = q(x, n, b)
        assert step is not None
        x, n = step
    return r


def trap(x, n, b):
    assert head(x, n, b) == b-2
    schedule, states = [], []
    for count in range(4):
        schedule.append(head(x, n, b))
        states.append(digits(x, n, b))
        nxt = q(x, n, b)
        if nxt is None:
            return count, schedule, states
        assert count < 3, (b, states)
        x, n = nxt
    raise AssertionError('unreachable')


def main():
    rows, witnesses = [], {}
    for b, maximum_width in ((3,6),(5,6),(7,5),(9,5),(11,5),
                             (19,6),(35,4),(51,3)):
        counts = Counter()
        dwell = {'Z':Counter(), 'H_below_b_minus_3':Counter()}
        stopping = Counter()
        for n in range(1, maximum_width+1):
            for x, ds in profiles(b, n):
                counts['complete_radial_profiles'] += 1
                s = summary(x, n, b)
                assert summary_from_digits(ds, b) == s
                counts['independent_summary_comparisons'] += 1
                nxt = q(x, n, b)
                if n >= 2 and s in (Z, H):
                    a, epsilon = head(x, n, b), inward(x, n, b)
                    assert nxt is not None
                    after = head(*nxt, b)
                    m = (b-1)//2
                    if s == Z:
                        assert a <= m-1 and after == 2*a+1+epsilon
                        dwell['Z'][run_bound(x, n, b, Z)] += 1
                    else:
                        assert m <= a <= 2*m
                        assert after == 2*a-2*m+1+epsilon
                        if a <= b-4:
                            dwell['H_below_b_minus_3'][run_bound(x, n, b, H)] += 1
                    counts['exact_head_drift_controls'] += 1
                if nxt is not None and b >= 11 and head(*nxt, b) == b-2:
                    y, w = nxt
                    counts['actual_image_terminal_traps'] += 1
                    epsilon = inward(y, w, b)
                    if not epsilon:
                        counts['zero_inward_carry_traps'] += 1
                        yy, ww = q(y, w, b)
                        assert head(yy, ww, b) == b-2
                        assert inward(yy, ww, b) == 1
                        if w >= 4:
                            yds = digits(y, w, b)
                            a1 = yds[1]+yds[-2]
                            assert b-4 <= a1 <= b-1
                            yyds = digits(yy, ww, b)
                            assert yyds[1]+yyds[-2] >= 2*b-10
                    count, schedule, states = trap(y, w, b)
                    stopping[count] += 1
                    key = str(count)
                    if key not in witnesses:
                        witnesses[key] = {'base':b, 'predecessor_digits':ds,
                            'defined_maps_after_image':count,
                            'image_head_schedule_including_terminal':schedule,
                            'image_states_digits':states}
                if nxt is not None and b % 16 == 3 and b >= 19:
                    y, w = nxt
                    if summary(y, w, b) == (0,0,0,0,1,1):
                        yy, ww = q(y, w, b)
                        out_summary = summary(yy, ww, b)
                        assert out_summary in (Z, (1,1,1,1,0,0))
                        counts['actual_image_000011_transitions'] += 1
                        if out_summary == Z:
                            assert head(yy, ww, b) == 0
                            counts['surviving_000011_zero_head_resets'] += 1
        rows.append({'base':b, 'maximum_source_width':maximum_width,
            'counts':dict(counts), 'dwell_histograms':{k:dict(sorted(v.items())) for k,v in dwell.items()},
            'terminal_trap_defined_map_histogram':dict(sorted(stopping.items()))})
    assert '3' in witnesses
    sources = [SCRIPT, PAPER, 'lychrelf/center_carry_summary.py',
               'docs/odd-kernel-head-provenance.md',
               'docs/odd-summary-image-provenance.md',
               'results/odd_summary_image_provenance.json']
    result = {'status':'summary_dwell_and_image_head_trap_verified',
        'Z_dwell_bound':'2^(r-1)*(A0+1)<=m',
        'H_low_head_dwell_bound':'2^(r-1)*(b-3-A0)<=m-2 when A0<=b-4',
        'dwell_width_guard':'retained width at least two',
        'image_head_trap_base_scope':'all odd b>=11',
        'image_head_trap_maximum_further_defined_maps':3,
        'independent_integer_summary_and_Q':True,
        'complete_controls':rows, 'terminal_witnesses':witnesses,
        'unbounded_proof_is_documented_not_inferred_from_controls':True,
        'eventual_H_only_infinite_orbit_requires_head_b_minus_3':True,
        'surviving_actual_image_000011_transition_resets_head_to_zero':True,
        'finite_seed_infinite_Q_orbit_constructed':False,
        'arbitrary_Q_termination_proved':False,
        'dwell_bound_optimality_asserted':False,
        'full_return_horizon_exclusion_proved':False,
        'ordinary_Lychrel_existence_asserted':False,
        'source_sha256':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    totals = Counter()
    for row in rows:
        totals.update(row['counts'])
    print(json.dumps({'status':result['status'], 'totals':dict(totals),
                      'three_map_witness':witnesses['3']}))


if __name__ == '__main__':
    main()
