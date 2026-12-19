"""Bounded independent review; does not replay the six-map symbolic product."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
AUTHOR_SCRIPT = 'scripts/verify_odd_valuation_three_six_map_kernel_filter.py'
AUTHOR_NOTE = 'docs/odd-valuation-three-six-map-kernel-filter.md'
AUTHOR_REPORT = 'results/odd_valuation_three_six_map_kernel_filter.json'
NOTE = 'docs/odd-valuation-three-six-map-kernel-filter-review.md'
SCRIPT = 'scripts/review_odd_valuation_three_six_map_kernel_filter.py'
REPORT = 'results/odd_valuation_three_six_map_kernel_filter_review.json'


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def evaluate(row, t, k):
    return row[0]*t+row[1]*k+row[2]


def bounds_by_vertices_and_supports(rows):
    # Every nonnegative row combination below is a valid support inequality.
    supports = [(a, c) for a, b, c in rows if b == 0]
    vertices = []
    for left, right in combinations(rows, 2):
        a, b, c = left
        A, B, C = right
        determinant = a*B-A*b
        if determinant:
            t = Fraction(b*C-B*c, determinant)
            k = Fraction(A*c-a*C, determinant)
            if all(evaluate(row, t, k) >= 0 for row in rows):
                vertices.append((t, k))
        if b*B < 0:
            supports.append((abs(B)*a+abs(b)*A, abs(B)*c+abs(b)*C))
    lower = max(Fraction(-c, a) for a, c in supports if a > 0)
    upper = min(Fraction(-c, a) for a, c in supports if a < 0)
    assert all(c >= 0 for a, c in supports if a == 0)
    assert vertices
    # Attained vertices and global support bounds independently certify extrema.
    assert min(t for t, k in vertices) == lower
    assert max(t for t, k in vertices) == upper
    return lower, upper, sorted(set(vertices))


def digits(value, width, base):
    result = []
    for _ in range(width):
        value, digit = divmod(value, base)
        result.append(digit)
    assert value == 0
    return result


def add_reversal(word, carry, base):
    result = []
    for left, right in zip(word, reversed(word)):
        carry, digit = divmod(left+right+carry, base)
        result.append(digit)
    return result, carry


def literal_trace(m, T):
    base = 2*m+1
    word = digits(2*T*(base+1)+1, 3, base)
    sources = []
    for step in range(1, 7):
        first, carry = add_reversal(word, 0, base)
        sources.append((word, first, carry))
        if carry:
            return step, sources
        second, final = add_reversal(first, 1, base)
        word = second+[final]
    return None, sources


def check_stored_cells(author):
    layers = author['symbolic']['complete_failure_containing_cells']
    assert list(map(len, layers)) == [0, 1, 0, 0, 1, 32]
    assert layers[1][0]['domain_nonnegative'] == [[-8, 1, 0], [-7, 1, -1], [8, -1, 0]]
    sixth, records = [], []
    for step in (5, 6):
        for index, cell in enumerate(layers[step-1]):
            domain = cell['domain_nonnegative']
            lower, upper, vertices = bounds_by_vertices_and_supports(domain)
            assert upper <= 18
            assert [str(lower), str(upper)] == cell['exact_integer_reduction']['t_projection']
            points = [(8*t+1, 2*k+1) for t in range(1, 19) for k in range(8*t+1)
                      if all(evaluate(row, t, k) >= 0 for row in domain)]
            assert [list(point) for point in points] == cell['exact_integer_reduction']['integer_m_T']
            for m, T in points:
                actual, trace = literal_trace(m, T)
                assert actual == step
                t, k = (m-1)//8, (T-1)//2
                source, first, carry = trace[-1]
                assert source == [evaluate(row, t, k) for row in cell['source_digits']]
                assert first == [evaluate(row, t, k) for row in cell['first_sum_digits']]
                assert carry == 1
            if step == 5:
                assert vertices == [(Fraction(3), Fraction(31, 2))]
                assert not points
            else:
                sixth.extend(points)
            records.append(dict(map=step, cell=index,
                                projection=[str(lower), str(upper)],
                                integer_points=points))
    assert len(sixth) == len(set(sixth)) == 19
    assert sorted(sixth) == [tuple(pair) for pair in author['symbolic']['sixth_map_failure_pairs']]
    return set(sixth), records


def independent_finite_controls(sixth):
    cases, failures = 0, []
    for m in range(9, 258, 8):
        for T in range(1, 2*m, 2):
            actual, trace = literal_trace(m, T)
            expected = 2 if T == 2*m-1 else (6 if (m, T) in sixth else None)
            assert actual == expected
            if actual:
                failures.append((m, T, actual))
            cases += 1
    large_m = [1753, 112345, 8*10**12+1, 8*10**30+1]
    selected = 0
    for m in large_m:
        labels = {1, 3, m-2, m, m+2, 2*m-3, 2*m-1}
        for denominator in (4, 8, 16):
            for numerator in range(1, denominator):
                center = (2*m*numerator//denominator) | 1
                labels.update(center+offset for offset in (-2, 0, 2)
                              if 1 <= center+offset < 2*m)
        for T in labels:
            actual, _ = literal_trace(m, T)
            assert actual == (2 if T == 2*m-1 else None)
            selected += 1
        base = 2*m+1
        actual, trace = literal_trace(m, 2*m-1)
        assert actual == 2
        assert trace[0] == ([base-3, base-3, 1], [base-2, base-6, base-1], 0)
        assert trace[1] == ([base-2, base-11, base-2, 1],
                            [base-1, base-13, base-12, 0], 1)
    return dict(complete_m_range='9,17,...,257', complete_kernels=cases,
                first_failures=failures, large_m_values=large_m,
                large_selected_kernels=selected,
                method='independent low-first digit columns with explicit carries')


def main():
    author = json.loads((ROOT/AUTHOR_REPORT).read_text())
    assert author['source_sha256'] == digest(AUTHOR_SCRIPT)
    sixth, cell_reviews = check_stored_cells(author)
    controls = independent_finite_controls(sixth)
    result = dict(status='bounded_independent_source_and_failure_cell_review_passed',
                  full_symbolic_product_replayed=False,
                  reviewed_failure_domains=34, bounded_failure_domains_recomputed=33,
                  sixth_map_integer_points=19, bounded_cell_reviews=cell_reviews,
                  independent_literal_controls=controls,
                  author_layer_counts_treated_as_author_execution_results=True,
                  source_sha256={name: digest(name) for name in
                                 (AUTHOR_SCRIPT, AUTHOR_NOTE, AUTHOR_REPORT, NOTE, SCRIPT)})
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({key: result[key] for key in
                      ('status', 'full_symbolic_product_replayed', 'reviewed_failure_domains',
                       'bounded_failure_domains_recomputed', 'sixth_map_integer_points')}))
    print(json.dumps({key: controls[key] for key in
                      ('complete_m_range', 'complete_kernels', 'large_selected_kernels')}))


if __name__ == '__main__':
    main()
