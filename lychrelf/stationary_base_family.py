"""An affine carry permutation for every base b=6n+4, n>=0."""
from fractions import Fraction
from itertools import combinations
from math import gcd
from .stationary_plateau_buffers import buffer_graph

ZERO = (0, 0, 0)
ONE = (0, 0, 1)
BASE = (6, 0, 4)
HALF = (3, 0, 2)
CLASSES = ('A', 'E', 'B', 'C', 'D')


def add(*values):
    return tuple(sum(v[i] for v in values) for i in range(3))


def scale(multiplier, value):
    return tuple(multiplier*x for x in value)


def sub(left, right):
    return add(left, scale(-1, right))


def number(value):
    return (0, 0, value)


def state(kind, x):
    if kind == 'A':
        return (ZERO, ZERO, ONE, ONE, add(x, ONE))
    if kind == 'E':
        return (ZERO, ZERO, ONE, ZERO, sub(HALF, ONE))
    if kind == 'B':
        return (ZERO, ONE, ONE, ZERO, sub(x, ONE))
    if kind == 'C':
        return (ONE, ZERO, ZERO, ONE, add(x, scale(-1, BASE), ONE))
    return (ONE, ONE, ZERO, ZERO, add(x, scale(-1, BASE), scale(-1, ONE)))


def rows():
    """All coefficients are [n,j,constant], with explicit unbounded domains."""
    definitions = (
        ('A', (0, 3, 1), [(1, 0, -1), (0, 1, 0), (1, -1, -1)], (6, -6, -2)),
        ('E', (3, 0, 1), [(1, 0, 0), (0, 1, 0), (0, -1, 0)], BASE),
        ('B', (3, 3, 4), [(1, 0, 0), (0, 1, 0), (1, -1, 0)], (12, -6, 4)),
        ('C', (6, 3, 4), [(1, 0, 0), (0, 1, 0), (1, -1, 0)], (6, -6, 1)),
        ('D', (9, 3, 7), [(1, 0, 0), (0, 1, 0), (1, -1, 0)], (12, -6, 7)),
    )
    return [{'class': name, 'x': x, 'domain_nonnegative': domain,
             'state': state(name, x), 'next_x': y}
            for name, x, domain, y in definitions]


def target_bounds(source, target, y):
    lower_upper = {'A': (ONE, (3, 0, -2)), 'E': ((3, 0, 1), (3, 0, 1)),
                   'B': ((3, 0, 4), BASE if source == 'E' else (6, 0, 1)),
                   'C': (BASE, (9, 0, 4)), 'D': ((9, 0, 7), (12, 0, 7))}
    lower, upper = lower_upper[target]
    return [sub(y, lower), sub(upper, y)]


def solve_columns(columns, goal):
    """Solve a full-column-rank rational system with at most three columns."""
    size = len(columns)
    matrix = [[Fraction(col[i]) for col in columns]+[Fraction(goal[i])] for i in range(3)]
    pivot = 0
    positions = []
    for column in range(size):
        chosen = next((r for r in range(pivot, 3) if matrix[r][column]), None)
        if chosen is None:
            return None
        matrix[pivot], matrix[chosen] = matrix[chosen], matrix[pivot]
        factor = matrix[pivot][column]
        matrix[pivot] = [x/factor for x in matrix[pivot]]
        for r in range(3):
            if r != pivot:
                factor = matrix[r][column]
                matrix[r] = [a-factor*b for a, b in zip(matrix[r], matrix[pivot])]
        positions.append(pivot)
        pivot += 1
    if any(all(matrix[r][c] == 0 for c in range(size)) and matrix[r][-1] != 0 for r in range(3)):
        return None
    return [matrix[r][-1] for r in positions]


def witness(constraints, goal):
    """Find a nonnegative rational conic combination proving goal>=0."""
    if tuple(goal) == ZERO:
        return []
    generators = list(constraints)+[ONE]
    for count in range(1, 4):
        for indices in combinations(range(len(generators)), count):
            weights = solve_columns([generators[i] for i in indices], goal)
            if weights is not None and all(w >= 0 for w in weights):
                return [[i, w.numerator, w.denominator] for i, w in zip(indices, weights) if w]
    return None


def symbolic_cells():
    """Exact affine certificates over unbounded real cones contain all integers."""
    result = []
    for row in rows():
        kind, y = row['class'], row['next_x']
        for target in (('B',) if kind == 'E' else CLASSES):
            constraints = row['domain_nonnegative']+target_bounds(kind, target, y)
            cell = {'source_class': kind, 'target_class': target,
                    'constraints_nonnegative': constraints}
            contradiction = witness(constraints, number(-1))
            if contradiction is not None:
                cell['infeasible_witness'] = contradiction
                result.append(cell)
                continue
            q, z = row['state'], state(target, y)
            c, d, e, f, k = q
            cc, dd, ee, ff, kk = z
            assert all(v[:2] == (0, 0) for v in q[:4]+z[:4])
            s = add(scale(1+d[2], BASE), scale(-1, k), number(-1), scale(-1, dd))
            u = add(s, c, scale(-cc[2], BASE))
            v = add(s, dd, scale(-d[2], BASE))
            t = add(u, v)
            a = add(t, e, scale(-ee[2], BASE))
            high = add(t, ff, scale(-f[2], BASE))
            identities = {'stationary_output': sub(add(a, k), s),
                          'target_pending_digit': sub(high, kk),
                          'low_carry_equals_source_high': sub(cc, d)}
            identity_proofs = {name: [witness(constraints, value), witness(constraints, scale(-1, value))]
                               for name, value in identities.items()}
            assert all(a is not None and b is not None for a, b in identity_proofs.values()), (kind, target)
            goals = {}
            for name, digit in (('source_pending', k), ('zlow', u), ('zhigh', v), ('flow', a), ('fhigh', kk)):
                goals[name+'_nonnegative'] = digit
                goals[name+'_below_base'] = add(BASE, number(-1), scale(-1, digit))
            goals['input_noncritical'] = (sub(s, BASE) if kind in ('B', 'D')
                                          else add(BASE, number(-2), scale(-1, s)))
            if kind == 'E':
                assert t == sub(BASE, ONE)
            else:
                goals['second_sum_noncritical'] = (sub(t, BASE) if kind in ('A', 'C')
                                                   else add(BASE, number(-2), scale(-1, t)))
            proofs = {name: witness(constraints, goal) for name, goal in goals.items()}
            assert all(value is not None for value in proofs.values()), (kind, target, goals, proofs)
            cell.update({'input_symbol': s, 'second_sum': t, 'zero_identities': identities, 'zero_identity_witnesses': identity_proofs,
                         'goals_nonnegative': goals, 'nonnegative_combination_witnesses': proofs})
            result.append(cell)
    return result


def instance(base):
    """Construct the finite permutation and its root cycle for a legal base."""
    if type(base) is not int or base < 4 or base % 6 != 4:
        raise ValueError('base must be an integer congruent to four modulo six')
    n = (base-4)//6
    records = []
    for row in rows():
        count = n if row['class'] == 'A' else 1 if row['class'] == 'E' else n+1
        for j in range(count):
            evaluate = lambda v: v[0]*n+v[1]*j+v[2]
            records.append({'class': row['class'], 'x': evaluate(row['x']),
                            'state': [evaluate(v) for v in row['state']], 'next_x': evaluate(row['next_x'])})
    indices = {(r['class'], r['x']): i for i, r in enumerate(records)}
    by_x = {r['x']: r['class'] for r in records if r['x'] != base}
    edges = []
    for source, row in enumerate(records):
        y = row['next_x']
        kind = ('B' if row['class'] == 'E' else 'C') if y == base else by_x[y]
        target = indices[kind, y]
        c, d, e, f, k = row['state']
        next_d = records[target]['state'][1]
        symbol = base*(1+d)-k-1-next_d
        edges.append([source, target, symbol])
    root = indices['C', base]
    current, pattern = root, []
    while True:
        _, current, symbol = edges[current]
        pattern.append(symbol)
        if current == root:
            break
    modulus = (2*base+7)//gcd((2*base+13)//3, 2*base+7)
    residue, order = (-2) % modulus, 1
    while residue != 1:
        residue = -2*residue % modulus
        order += 1
    assert len(pattern) == order-1
    return {'base': base, 'states': records, 'edges': edges, 'root': root,
            'pattern': pattern, 'order_modulus': modulus, 'multiplicative_order': order,
            'buffer_graph': buffer_graph(base, pattern)}


def build_certificate():
    return {'schema': 'stationary-base-family-v1',
            'all_bases_congruent_to_four_modulo_six': True,
            'base_parameter': 'b=6n+4, n>=0 integer',
            'symbolic_rows': rows(), 'symbolic_cells': symbolic_cells(),
            'finite_instances': [instance(base) for base in range(4, 125, 6)],
            'arbitrary_finite_centers_and_digit_splits': True,
            'prefix_pairs_lost_per_map': 1,
            'exact_constructed_pattern_period_formula': 'ord_D(-2)-1',
            'order_modulus_formula': '(2b+7)/gcd((2b+13)/3,2b+7)',
            'complete_base_classification_asserted': False,
            'shortest_unrestricted_root_return_asserted': False,
            'one_fixed_finite_seed_infinite_survival_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
