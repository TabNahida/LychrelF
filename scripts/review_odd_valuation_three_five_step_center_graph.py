"""Independently audit D5 local centers and mixed-width return reduction."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from math import gcd
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
AUTHOR_NOTE = 'docs/odd-valuation-three-five-step-center-graph.md'
AUTHOR_SCRIPT = 'scripts/verify_odd_valuation_three_five_step_center_graph.py'
AUTHOR_REPORT = 'results/odd_valuation_three_five_step_center_graph.json'
NOTE = 'docs/odd-valuation-three-five-step-center-graph-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_five_step_center_graph.py'
REPORT = 'results/odd_valuation_three_five_step_center_graph_review.json'


def digest(path):
    return sha256((ROOT/path).read_bytes()).hexdigest()


def canonical(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def preserve_saved(record):
    count = 0
    for key, value in record.items():
        if key == 'overview_documents_sha256':
            continue
        if key.endswith('sha256') and isinstance(value, dict):
            for path, expected in value.items():
                assert digest(path) == expected, path
                count += 1
        elif key.endswith('_sha256') and isinstance(value, str) and isinstance(record.get(key[:-7]), str):
            assert digest(record[key[:-7]]) == value
            count += 1
        elif isinstance(value, dict):
            count += preserve_saved(value)
    return count


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    record = json.loads((ROOT/BASELINE).read_text())
    assert preserve_saved(record) == 2346
    assert len(set(record['inherited_non_overview_files_sha256']) | set(record['new_files_sha256'])) == 2331


def linear(*terms):
    return tuple(sum(items) for items in zip(*terms))


def times(n, expression):
    return tuple(n*x for x in expression)


def at(expression, point):
    return expression[0]*point[0]+expression[1]*point[1]+expression[2]


def vertices_and_rays(domain):
    """Enumerate exact two-dimensional half-plane vertices and recession rays."""
    vertices, rays = set(), set()
    for (a,b,c),(d,e,f) in combinations(domain, 2):
        determinant = a*e-b*d
        if determinant:
            point = (Fraction(b*f-c*e, determinant), Fraction(c*d-a*f, determinant))
            if all(at(row, point) >= 0 for row in domain):
                vertices.add(point)
    for a,b,_ in domain:
        for sign in (-1,1):
            x,y = sign*b,-sign*a
            divisor = gcd(abs(x),abs(y))
            if not divisor:
                continue
            ray = (x//divisor,y//divisor)
            if all(A*ray[0]+B*ray[1] >= 0 for A,B,_ in domain):
                rays.add(ray)
    assert vertices and rays
    return sorted(vertices), sorted(rays)


def nonnegative(expression, vertices, rays):
    assert all(at(expression, point) >= 0 for point in vertices), expression
    assert all(expression[0]*x+expression[1]*y >= 0 for x,y in rays), expression


def expected_cells():
    base = [(1,0,-1),(0,1,0),(2,-1,-1)]
    return [
        (0,(0,0,0),base+[(1,-1,-1),(1,-2,-1)], [(1,0)],[(1,0),(2,1)]),
        (0,(0,1,0),base+[(1,-1,-1),(-1,2,0)], [(2,1)],[(1,1),(2,1)]),
        (0,(1,1,1),base+[(1,-1,0),(-1,1,0)], [(1,1)],[(1,1)]),
        (1,(1,0,1),base+[(-1,1,-1),(3,-2,0)], [(2,3)],[(1,1),(2,3)]),
        (1,(1,1,1),base+[(-1,1,-1),(-3,2,-1)], [(3,5)],[(1,2),(2,3)]),
    ]


def check_affine_certificate(saved):
    by_key = {}
    for case in saved['affine_cases']:
        key = case['delta'],tuple(case['second_carries']),case['a'],case['e'],case['f']
        assert key not in by_key
        by_key[key] = case
    assert len(by_key) == 40
    b,W = (4,0,3),(0,2,1)
    top = (4,0,2)
    checks, interpolation_checks, cell_geometry = 0,0,[]
    for delta,carries,domain,known_vertices,known_rays in expected_cells():
        vertices,rays = vertices_and_rays(domain)
        assert vertices == known_vertices and rays == known_rays
        cell_geometry.append(dict(delta=delta,carries=carries,vertices=known_vertices,rays=rays))
        C,J,F = carries
        for a,e,f in product((0,1),repeat=3):
            row = by_key[(delta,carries,a,e,f)]
            assert row['domain_nonnegative'] == [list(x) for x in domain]
            # Derive all digits using the four addition equations and their carries.
            r = (2*f,1,f)
            source_sum = linear(r,times(1-a,b))
            first = [linear(source_sum,(0,0,a),times(a-1,b)),
                     linear(source_sum,(0,0,1-a),times(a-1,b))]
            pair_sum = linear(*first)
            p1 = [linear(pair_sum,(0,0,e),times(-f,b)),
                  linear(pair_sum,(0,0,f),times(-f,b)),(0,0,1-e+f)]
            outer = linear(p1[0],p1[2])
            final_first = [outer,linear(times(2,p1[1]),times(-delta,b)),linear(outer,(0,0,delta))]
            mirror_sum = linear(final_first[0],final_first[2])
            last = [linear(mirror_sum,(0,0,1),times(-C,b)),
                    linear(times(2,final_first[1]),(0,0,C),times(-J,b)),
                    linear(mirror_sum,(0,0,J),times(-F,b)),(0,0,F)]
            assert row['source_sum'] == list(source_sum)
            assert row['P1_center'] == [list(d) for d in p1]
            assert row['residual_digits'] == [list(d) for d in last]
            inequalities = [source_sum,linear(times(2,top),times(-1,source_sum))]
            for d in first+p1+final_first+last:
                inequalities.extend([d,linear(top,times(-1,d))])
            for expression in inequalities:
                nonnegative(expression, vertices, rays)
            checks += len(inequalities)
            # Each side has degree <=3 in h and <=1 in k. Eight exact samples
            # on a 4-by-2 Cartesian grid certify polynomial identity globally.
            for h,k in product(range(4),range(2)):
                base,parameter = at(b,(h,k)),at(W,(h,k))
                actual = sum(at(d,(h,k))*base**i for i,d in enumerate(last))
                expected = 2*parameter*(base+1)**2+(2-delta)*base**2+3+delta
                assert actual == expected
                interpolation_checks += 1
    assert checks == saved['proved_integer_inequalities'] == 1040
    assert saved['residual_polynomial_identity_cases'] == 40
    return dict(method='exact polygon vertices and recession rays; no Fourier-Motzkin import',
                affine_cases=40,proved_real_affine_inequalities=checks,
                exact_polynomial_interpolation_evaluations=interpolation_checks,
                polynomial_degree_bounds=dict(h=3,k=1),cell_geometry=cell_geometry)


def reverse_integer(value,width,base):
    result = 0
    for _ in range(width):
        value,remainder = divmod(value,base)
        result = result*base+remainder
    assert value == 0
    return result


def digits(value,width,base):
    out = []
    for _ in range(width):
        value,remainder = divmod(value,base)
        out.append(remainder)
    assert value == 0
    return out


def integer_center(base,a,e,f,x,y):
    modulus = base**2
    first_carry,first = divmod(x+base*y+y+base*x+a,modulus)
    if first_carry != 1-a:
        return None
    second_carry,second = divmod(first+reverse_integer(first,2,base)+e,modulus)
    if second_carry != f:
        return None
    p1 = second+(1-e+f)*modulus
    first = p1+reverse_integer(p1,3,base)
    if first >= base**3:
        return None
    return p1,first+reverse_integer(first,3,base)+1


def k4(m,W):
    b = 2*m+1
    delta = int(W>m)
    return 2*W*(b+1)**2+(2-delta)*b*b+3+delta


def literal_local_controls():
    records = []
    for m in (3,7,11,15,21,37):
        b = 2*m+1
        counts = Counter()
        tuples = set()
        for a,e,f,x,y in product((0,1),(0,1),(0,1),range(b),range(b)):
            actual = integer_center(b,a,e,f,x,y)
            r = x+y-b*(1-a)
            W = 2*r+1-2*m*f
            wanted = 0 <= r <= b-2 and f == int(r>=m) and W % 2 == 1 and 1 <= W <= 2*m-3
            assert (actual is not None) == wanted
            if wanted:
                p1,value = actual
                assert digits(p1,3,b) == [W+e-f,W,1-e+f]
                assert value == k4(m,W)
                counts[W] += 1
                tuples.add((a,e,f,x+y))
        assert counts == Counter({W:4*b for W in range(1,2*m-2,2)})
        assert len(tuples) == 8*(m-1)
        records.append(dict(m=m,base=b,all_choices=8*b*b,accepted=4*b*(m-1),
                            distinct_carry_sum_tuples=len(tuples),residual_count=len(counts)))
    # Large parameters exercise all branch boundaries, without pretending a finite
    # sample proves the unbounded theorem already certified above.
    large = []
    for m in (73,112345,1000000001):
        for W in sorted(set((1,3,m-2,m,m+2,2*m-5,2*m-3))):
            if not 1 <= W <= 2*m-3:
                continue
            for a,e,f in product((0,1),repeat=3):
                r = (W-1)//2+m*f
                t = r+(2*m+1)*(1-a)
                x = min(t,2*m)
                y = t-x
                actual = integer_center(2*m+1,a,e,f,x,y)
                assert actual is not None and actual[1] == k4(m,W)
            large.append([m,W])
    exception = integer_center(3,1,1,0,0,0)
    assert exception is not None and digits(exception[0],3,3) == [2,1,0]
    assert digits(exception[1],4,3) == [2,2,2,1]
    return dict(exhaustive_records=records,total_source_choices=sum(r['all_choices'] for r in records),
                large_boundary_parameters=large,base_three_excluded_domain_control=dict(
                    source_digits=[0,0],bits=[1,1,0],P1_center=[2,1,0],residual=[2,2,2,1]))


def q_digits(ds,b):
    carry,first = 0,[]
    for j in range(len(ds)):
        total = ds[j]+ds[-1-j]+carry
        carry = int(total>=b)
        first.append(total-carry*b)
    if carry:
        return None
    carry,second = 1,[]
    for j in range(len(ds)):
        total = first[j]+first[-1-j]+carry
        carry = int(total>=b)
        second.append(total-carry*b)
    return second+[carry]


def base147_control(saved):
    old_name = 'results/odd_valuation_three_center_return_reduction_review.json'
    old = json.loads((ROOT/old_name).read_text())
    orbit = old['base147_modular_reference']['root_orbit']
    assert len(orbit) == 42 and orbit[0] == 153
    assert all((-2*x)%301 == y for x,y in zip(orbit,orbit[1:]+orbit[:1]))
    states = []
    for w in orbit:
        if 1 <= w <= 74:
            states.append((0,w-1))
        elif 76 <= w <= 149:
            states.append((1,w-3))
        elif 152 <= w <= 225:
            states.append((0,w-152))
        elif 227 <= w <= 300:
            states.append((1,w-154))
        else:
            raise AssertionError(w)
    S = [147*(1+d)-p-1-states[(j+1)%42][0] for j,(d,p) in enumerate(states)]
    expected = {record['W']:record for record in saved['vertex_records']}
    records,failures,survivors,columns = [],0,0,0
    for W in range(1,144,2):
        word = digits(k4(73,W),4,147)
        trace = [(sum(d*147**j for j,d in enumerate(word)),len(word))]
        found = []
        for step in range(1,85):
            out = q_digits(word,147)
            columns += len(word)*(1 if out is None else 2)
            if out is None:
                record = dict(W=W,first_undefined_map=step,trace_sha256=canonical(trace))
                failures += 1
                break
            word = out
            trace.append((sum(d*147**j for j,d in enumerate(word)),len(word)))
            if len(word)>=84 and [word[j]+word[-1-j] for j in range(42)] == S:
                found.append(step)
        else:
            assert not found
            record = dict(W=W,first_undefined_map=None,first_S_map=None,trace_sha256=canonical(trace))
            survivors += 1
        assert not found
        assert record == expected[W]
        records.append(record)
    assert (failures,survivors) == (26,46)
    assert old['complete_center_graph']['vertices'] == 73
    assert old['complete_center_graph']['edges'] == []
    return dict(new_width_four_vertices=72,first_entry_horizons=[83,84],failures=failures,
                survivors_without_S=survivors,edges=[],every_defined_map_checked_for_S=True,
                elementary_digit_columns=columns,record_sha256=canonical(records),
                frozen_width_three_vertices_imported=73,union_vertices=145,union_edges=[],
                old_width_three_trajectories_replayed=False)


def timing_and_bounds():
    durations,inductions = 0,0
    for L in (3,4,42,74154):
        c = 2*L-5
        for length in range(1,9):
            for widths in product((3,4),repeat=length+1):
                times = [2*L+y-x for x,y in zip(widths,widths[1:])]
                assert min(times)>0 and sum(times)==2*L*length+widths[-1]-widths[0]
                durations += 1
        # Finite controls for the strong-induction arithmetic, not a test-based
        # replacement for the proof of cycle equivalence or no recovery.
        for H in (0,1,3,9):
            for n in range(2*L,2*L+50):
                for j in range(6):
                    remainder = n+j-2*L
                    assert 1+(H+1+remainder//c) <= H+1+n//c
                    inductions += 1
                for depth in range(H+3,H+9):
                    lower_for_remainder = 2*L+c*(depth-H-3)
                    assert lower_for_remainder+c == 2*L+c*(depth-H-2)
    return dict(width_path_checks=durations,descent_induction_controls=inductions,
                shortest_positive_duration=5,states_with_same_parameter_and_distinct_widths=2)


def rejection_controls(saved):
    mutations = []
    altered = deepcopy(saved)
    altered['affine_cases'].pop()
    mutations.append(('omitted_affine_cell',altered))
    altered = deepcopy(saved)
    altered['affine_cases'][0]['residual_digits'][0][2] += 1
    mutations.append(('changed_residual_digit',altered))
    altered = deepcopy(saved)
    altered['affine_cases'][0]['domain_nonnegative'][0][2] -= 1
    mutations.append(('changed_domain_endpoint',altered))
    altered = deepcopy(saved)
    altered['affine_cases'][0]['second_carries'][0] = 1
    mutations.append(('changed_low_carry',altered))
    rejected = []
    for label,record in mutations:
        try:
            check_affine_certificate(record)
        except (AssertionError,KeyError):
            rejected.append(label)
        else:
            raise AssertionError(label)
    assert k4(3,3) != 2*3*8**2+49+4
    rejected.append('incorrect_delta_at_W_equal_m')
    assert integer_center(7,1,0,0,2,0) is None
    rejected.append('admitted_largest_W')
    return rejected


def main():
    preservation()
    saved = json.loads((ROOT/AUTHOR_REPORT).read_text())
    assert saved['status'] == 'D5_local_residual_family_and_mixed_width_return_reduction_verified'
    for path,expected in saved['source_sha256'].items():
        assert digest(path) == expected,path
    symbolic = check_affine_certificate(saved['symbolic_local_family'])
    local = literal_local_controls()
    graph = base147_control(saved['new_base147_width_four_control'])
    timings = timing_and_bounds()
    negatives = rejection_controls(saved['symbolic_local_family'])
    for flag in ('complete_base224691_graph_evaluated','complete_local_fifth_entry_gate_claimed',
                 'globally_reachable_local_tuple_claimed','unconditional_graph_acyclicity_claimed',
                 'arbitrary_Q_termination_claimed','ordinary_lychrel_construction_claimed'):
        assert saved[flag] is False
    sources = set(saved['source_sha256']) | {AUTHOR_NOTE,AUTHOR_SCRIPT,AUTHOR_REPORT,NOTE,SCRIPT}
    result = dict(status='D5_local_center_family_and_mixed_width_graph_independently_reviewed',
                  baseline_sha256=BASELINE_SHA,preserved_direct_bindings=2346,
                  preserved_distinct_non_overview_paths=2331,
                  symbolic_independent_review=symbolic,integer_local_controls=local,
                  base147_independent_digit_reconstruction=graph,timing_and_bound_controls=timings,
                  rejected_mutation_controls=negatives,
                  mathematical_review='local completeness, short horizons, first-entry graph, cycle equivalence and acyclic bounds',
                  producer_arithmetic_imported=False,historical_products_or_test_suites_replayed=False,
                  general_graph_acyclicity_claimed=False,large_base_graph_evaluated=False,
                  arbitrary_Q_termination_claimed=False,ordinary_lychrel_construction_claimed=False,
                  source_sha256={path:digest(path) for path in sorted(sources)})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print(json.dumps(dict(status=result['status'],affine_cases=40,inequalities=1040,
                          literal_choices=local['total_source_choices'],width_four_vertices=72,
                          negative_controls=len(negatives))))


if __name__ == '__main__':
    main()
