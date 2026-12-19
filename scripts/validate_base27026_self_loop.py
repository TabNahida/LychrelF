"""Independent integer checks for the base-27026 all-index certificate."""

from hashlib import sha256
from math import comb
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def apply(matrix, vector):
    return [sum(matrix[i][j]*vector[j] for j in range(len(vector))) for i in range(len(matrix))]


def order(value, prime):
    assert value != 0
    power = 0
    while divmod(value, prime)[1] == 0:
        value //= prime
        power += 1
    return power


def main():
    path = 'results/base27026_self_loop.json'
    report = json.loads((ROOT/path).read_text())
    for p, expected in report['source_and_artifact_sha256'].items():
        assert sha256((ROOT/p).read_bytes()).hexdigest() == expected, p
    t = [[0, 1, 0], [0, 0, 1], [64, 12, -3]]
    v = [-1, -39593, 81327]
    assert report['transfer_matrix'] == t and report['initial_C'] == v
    cube = [[0]*3 for _ in range(3)]
    for j in range(3):
        column = [int(i == j) for i in range(3)]
        for _ in range(3):
            column = apply(t, column)
        for i in range(3):
            cube[i][j] = column[i]
    assert cube == report['matrix_cube']
    b = report['lift_matrix']
    assert all(cube[i][j] == int(i == j)+3*b[i][j] for i in range(3) for j in range(3))
    derivative = apply(b, v)[0]
    assert derivative == report['projected_lift'] == -239720 and derivative % 3 != 0
    assert [[x % 3 for x in row] for row in t] == [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    assert [x % 3 for x in v] == [2, 1, 0] == report['mod3_initial_state']
    current = [x % 19 for x in v]
    start, observed = current[:], []
    while current not in observed:
        observed.append(current)
        current = [x % 19 for x in apply(t, current)]
    assert current == start and observed == report['mod19_state_orbit'] and len(observed) == 9
    assert -2305 % 19 == 13 == report['mod19_second_target']
    assert all(row[0] != 13 for row in observed)
    # Bounded checks of the binomial valuation inequality supplement its
    # all-k proof in the document; these checks do not establish that proof.
    binomial_controls = 0
    for m in range(1, 129):
        for k in range(2, m+1):
            assert k*comb(m, k) == m*comb(m-1, k-1)
            assert order(3**k*comb(m, k), 3) >= order(m, 3)+2
            binomial_controls += 1
    current, count = v[:], 0
    for n in range(1003):
        if n:
            got, want = order(current[0]+1, 3), order(n, 3)
            assert got == want
            assert report['finite_controls']['valuation_checks'][n-1] == {
                'n': n, 'v3_C_plus_one': got, 'v3_n': want}
            count += 1
        if n == 8:
            assert current[0]+1 == -747767168
            assert order(current[0]+1, 2) == 7 != order(n, 2)+3
        current = [current[1], current[2], 64*current[0]+12*current[1]-3*current[2]]
    assert count == report['finite_controls']['maximum_n'] == 1002
    frozen = json.loads((ROOT/'results/width15_carry_pumping.json').read_text())
    classification = json.loads((ROOT/'results/parametric_core_layers_width15.json').read_text())
    assert frozen['new_base_recurrences']['27026']['all_index_necessary_center_numerators'] == [-1, -2305]
    templates = [r for r in frozen['unresolved_templates'] if r['original_base'] == 27026]
    assert templates == report['resolved_templates'] and len(templates) == 2
    for r in templates:
        state = classification['accepting_paths'][r['source_row']]['symbolic_state_path'][r['insertion_depth']]
        assert state == report['shared_initial_state'] == {
            'low_digit': [1, -2, 16], 'high_image_digit': [5, -2, 8], 'carries': list(map(int, '00001100'))}
        assert r['algebra_id'] == 17 and r['loop'] == ['00001100'] and r['parity'] == 'odd'
        assert r['suffix'] == ['01001001', '11010010', '10110001', '00110111', '00111111']
    sources = [path, 'scripts/validate_base27026_self_loop.py', 'docs/base27026-self-loop.md']
    result = {'status': 'independent_integer_certificate_checks_passed',
        'matrix_lifting_identity_checked': True, 'projected_lift_is_3adic_unit': True,
        'closed_mod19_states': 9, 'finite_valuation_controls': count,
        'bounded_binomial_inequality_controls': binomial_controls,
        'resolved_template_identities_checked': 2,
        'sources_and_artifacts_sha256': {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
        'scope': 'Exact matrix and closed-orbit certificate checks plus finite transcription controls; the all-index lifting proof is documented separately.'}
    (ROOT/'results/base27026_self_loop_validation.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: v for k, v in result.items() if k != 'sources_and_artifacts_sha256'}))


if __name__ == '__main__':
    main()
