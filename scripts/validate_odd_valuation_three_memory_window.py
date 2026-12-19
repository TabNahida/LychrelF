"""Check unbounded linear margins and raw controls for a parity-free window."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_odd_repeated_preimage_strips import raw_edges
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/complete_pulse_checkpoint_verification.json'
BASELINE_SHA = '25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5'
NOTE = 'docs/odd-valuation-three-memory-window.md'
REPORT = 'results/odd_valuation_three_memory_window_validation.json'
SOURCES = (BASELINE, NOTE, 'scripts/validate_odd_valuation_three_memory_window.py',
           'docs/odd-valuation-three-local-windows.md',
           'results/odd_valuation_three_local_windows_validation.json',
           'docs/odd-pulse-lifted-memory.md', 'docs/odd-pulse-memory.md',
           'docs/odd-pulse-short-memory-fatal-words.md',
           'scripts/validate_odd_repeated_preimage_strips.py')


def add(*xs):
    return tuple(sum(v) for v in zip(*xs))


def mul(k, x):
    return tuple(F(k)*a for a in x)


def sub(x, y):
    return add(x, mul(-1, y))


M, BUDGET, R, MEMORY, C, ONE = [tuple(F(i == j) for i in range(6)) for j in range(6)]
LOWER = mul(F(1, 16), add(mul(11, M), BUDGET, mul(8, ONE)))
UPPER = mul(F(1, 32), add(mul(23, M), mul(-1, BUDGET), mul(-12, ONE)))


def margins():
    r1 = add(mul(2, M), mul(-2, R), mul(-1, C))
    r2 = add(mul(4, R), mul(2, C), mul(-2, M))
    r3 = add(mul(6, M), mul(-8, R), mul(-4, C))
    alpha = mul(F(1, 2), add(mul(5, M), mul(2, ONE), mul(-4, R), mul(-2, C), mul(-1, MEMORY)))
    beta = mul(F(1, 2), add(mul(8, R), mul(-5, M), mul(4, C), MEMORY, mul(-4, ONE)))
    gamma = mul(F(1, 2), add(mul(15, M), mul(6, ONE), mul(-16, R), mul(-8, C), mul(-1, MEMORY)))
    final = mul(F(1, 2), add(mul(32, R), mul(16, C), MEMORY, mul(-23, M), mul(-8, ONE)))
    rows = [('nonempty_real_interval', sub(UPPER, LOWER), True)]
    for name, r in (('r1', r1), ('r2', r2)):
        rows += [(name+'_above_half', sub(r, mul(F(1, 2), M)), True),
                 (name+'_below_m', sub(M, r), True)]
    rows += [('r3_positive', r3, True), ('r3_below_half', sub(mul(F(1, 2), M), r3), True)]
    for h in (-3, -1, 1, 3):
        rho = add(R, mul(F(1, 2), MEMORY), mul(F(h, 2), M))
        if h == -3:
            rows.append(('height_minus3_illegal', sub(mul(-1, ONE), rho), True))
        elif h == 3:
            rows.append(('height_plus3_illegal', sub(rho, add(mul(2, M), ONE)), True))
        else:
            rows += [(f'height_{h}_positive', rho, True),
                     (f'height_{h}_below_2m', sub(mul(2, M), rho), True)]
    rows += [('alpha_interior_lower', sub(alpha, add(M, mul(2, ONE))), False),
             ('alpha_interior_upper', sub(add(mul(2, M), mul(-1, ONE)), alpha), False),
             ('beta_interior_lower', sub(beta, ONE), False),
             ('beta_interior_upper', sub(add(M, mul(-2, ONE)), beta), False),
             ('gamma_interior_lower', sub(gamma, add(M, mul(2, ONE))), False),
             ('gamma_interior_upper', sub(add(mul(2, M), mul(-1, ONE)), gamma), False),
             ('fourth_difference_below_minus1', sub(mul(-2, ONE), final), False)]
    bounds = [
        ('alpha', alpha, mul(F(1, 16), add(mul(17, M), mul(-7, BUDGET), mul(12, ONE))),
         mul(F(1, 8), add(mul(9, M), mul(3, BUDGET)))),
        ('beta', beta, mul(F(1, 4), sub(M, BUDGET)),
         mul(F(1, 8), add(mul(3, M), mul(3, BUDGET), mul(-12, ONE)))),
        ('gamma', gamma, mul(F(1, 4), add(mul(7, M), mul(-1, BUDGET), mul(8, ONE))),
         add(mul(2, M), mul(-1, ONE))),
    ]
    for name, expression, low, high in bounds:
        rows += [(name+'_stated_lower', sub(expression, low), False),
                 (name+'_stated_upper', sub(high, expression), False)]
    return rows


def endpoint_margins():
    records = []
    for name, expr, strict in margins():
        for side, sign, c in product((0, 1), (-1, 1), (0, 1)):
            endpoint = (LOWER, UPPER)[side]
            am = expr[0]+expr[2]*endpoint[0]
            aS = expr[1]+expr[2]*endpoint[1]+expr[3]*sign
            a0 = expr[5]+expr[2]*endpoint[5]+expr[4]*c
            coefficients = [9*am+aS, am, 33*am+aS+a0]
            assert all(a >= 0 for a in coefficients), (name, side, sign, c, coefficients)
            assert not strict or coefficients[-1] > 0, (name, coefficients)
            records.append({'margin': name, 'r_endpoint': side, 's_sign': sign, 'c': c,
                            'strict': strict, 'u_v_constant': list(map(str, coefficients))})
    return records


def raw_control(m, budget, r, c, s):
    b = 2*m+1
    r1, r2, r3 = 2*m-2*r-c, 4*r+2*c-2*m, 6*m-8*r-4*c
    outputs = [3*m+1-r-c, m-1-r1, 3*m+1-r2, m-1-r3]
    states = set()
    for h, a, d, e, f in product((-1, 1), (0, 1), (0, 1), (0, 1), (0, 1)):
        assert (2*r+s+h*m) % 2 == 0
        rho = (2*r+s+h*m)//2
        p = rho-e+f
        if 0 <= p < b:
            states.add((a, d, e, f, p))
    counts, hashes = [len(states)], []
    for output in outputs:
        states = {target for state in states for y in (output, output+m)
                  for _, target in raw_edges(b, state, y)}
        counts.append(len(states))
        hashes.append(sha256(json.dumps(sorted(states), separators=(',', ':')).encode()).hexdigest())
    assert not states, (m, budget, r, c, s, counts)
    raw_edges.cache_clear()
    return {'m': m, 'S': budget, 'r': r, 'c': c, 's': s,
            'layer_counts': counts, 'successor_frontier_sha256': hashes}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2242
    exact = endpoint_margins()
    controls = []
    for m, budget in product((33, 41, 49, 57, 65, 73, 81, 97, 129, 257, 513, 1025), (1, 3, 5, 9)):
        if m < 9*budget+24:
            continue
        low = -(-(11*m+budget+8)//16)
        high = (23*m-budget-12)//32
        if low > high:
            continue
        for r, c, s in product(sorted({low, high, (low+high)//2}), (0, 1), sorted({-budget, -1, 1, budget})):
            controls.append(raw_control(m, budget, r, c, s))
            N = 4*m+9
            w = r+2 if c else r+2*m+6
            if c:
                assert 22*N+8*budget+122 <= 128*w <= 23*N-4*budget+1
            else:
                assert 86*N+8*budget+58 <= 128*w <= 87*N-4*budget-63
    data = {
        'status': 'parity_free_window_exact_margins_and_selected_raw_controls_verified',
        'separate_mathematical_review_recorded_at_creation': False,
        'scope': 'Exact one-row valuation-three tail; local parity-free sufficient window for odd m and odd s,h.',
        'parameter_domain': 'S>=1, m>=9S+24; no upper bound on m or S.',
        'all_history_memory_bound': '|s_j|<=6j-11 on the usable interior reference segment',
        'requires_inevitable_orbit_encounter_for_global_extinction': True,
        'global_extinction_asserted': False, 'ordinary_lychrel_construction_asserted': False,
        'finite_controls_used_as_unbounded_proof': False,
        'exact_affine_endpoint_margins': exact, 'selected_raw_controls': controls,
        'summary': {'margin_types': len(margins()), 'exact_endpoint_margins': len(exact),
                    'selected_complete_raw_windows': len(controls),
                    'raw_columns': 4*len(controls)},
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'source_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in SOURCES},
    }
    (ROOT/REPORT).write_text(json.dumps(data, indent=2)+'\n')
    print(json.dumps({'status': data['status'], **data['summary']}))


if __name__ == '__main__':
    main()
