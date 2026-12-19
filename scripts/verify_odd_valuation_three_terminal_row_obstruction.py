"""Audit root survivors, a fourth-row capacity gap, and an affine local survivor."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_odd_single_critical_depth import integer_columns, raw_columns, plus, times

BASELINE = 'results/higher_valuation_checkpoint_verification.json'
BASELINE_SHA = '75d9c9640863a8f67698bb08850a07855022e2c99a33ef1bc613dc810dc3a6e7'
OLD_CERTIFICATE = 'results/odd_higher_valuation_entries_certificate.json.gz'
OLD_REPORT = 'results/odd_higher_valuation_entries_validation.json'
NOTE = 'docs/odd-valuation-three-terminal-row-obstruction.md'
SCRIPT = 'scripts/verify_odd_valuation_three_terminal_row_obstruction.py'
REPORT = 'results/odd_valuation_three_terminal_row_obstruction.json'
AFFINE_PATH = (
    ((0, 0, 1, 1, (32, 26)), (0, 0, 1, 1, (32, 26)), (0, 0, 1, 1, (32, 26)), (0, 0, 0, 0, (32, 26))),
    ((0, 1, 1, 1, (448, 381)), (0, 1, 1, 0, (448, 380)), (0, 1, 1, 0, (448, 380)), (0, 1, 0, 0, (448, 381))),
    ((1, 0, 1, 1, (128, 108)), (1, 1, 0, 0, (384, 325)), (1, 0, 0, 1, (256, 217)), (1, 0, 0, 0, (192, 162))),
    ((1, 0, 1, 1, (0, 0)), (1, 0, 0, 1, (128, 110)), (0, 0, 1, 1, (320, 273)), (0, 0, 0, 0, (224, 191))),
    ((1, 0, 1, 1, (0, 0)), (0, 0, 1, 1, (384, 325)), (0, 0, 1, 1, (128, 106)), (0, 1, 0, 0, (96, 79))),
    ((0, 0, 1, 1, (512, 433)), (0, 0, 1, 1, (128, 108)), (0, 1, 1, 0, (192, 164)), (1, 0, 0, 0, (256, 220))),
    ((0, 0, 1, 0, (0, 3)), (0, 1, 1, 0, (128, 110)), (1, 1, 0, 0, (128, 107)), (0, 1, 0, 0, (320, 268))),
    ((0, 0, 0, 1, (512, 425)), (1, 1, 0, 0, (128, 101)), (1, 1, 0, 0, (448, 378)), (1, 1, 0, 0, (416, 355))),
    ((0, 0, 1, 0, (0, 21)), (1, 0, 0, 1, (128, 128)), (1, 1, 0, 0, (128, 120)), (1, 0, 0, 0, (160, 139))),
    ((0, 0, 0, 1, (512, 389)), (0, 0, 1, 1, (128, 67)), (1, 1, 0, 0, (192, 130)), (0, 1, 0, 0, (448, 360))),
    ((0, 0, 1, 0, (0, 93)), (0, 1, 1, 0, (128, 196)), (1, 0, 0, 1, (128, 186)), (1, 1, 0, 0, (128, 167))),
    ((0, 0, 0, 1, (512, 245)), (1, 1, 0, 0, (128, -75)), (0, 1, 1, 0, (448, 211)), (1, 0, 0, 0, (352, 155))),
    ((0, 0, 1, 0, (0, 381)), (1, 0, 0, 1, (128, 484)), (1, 0, 0, 1, (128, 465)), (0, 1, 0, 0, (224, 512))),
    ((0, 0, 0, 1, (512, -331)), (0, 0, 1, 1, (128, -649)), (0, 1, 1, 0, (192, -573)), (1, 0, 0, 0, (128, -582))),
    ((0, 0, 1, 0, (0, 1533)), (0, 1, 1, 0, (128, 1632)), (1, 1, 0, 0, (128, 1605)), (0, 0, 0, 0, (448, 1819))),
)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2269
    assert len(set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])) == 2255


def normalized(row):
    a, d, e, f, p = row
    return a, d, e, p+e-f


def extract_root_survivor(data):
    witness = data['literal_witness']
    paths, prefixes, refs = witness['carry_paths'], witness['source_to_target_prefixes'], data['stationary_states']
    assert refs[696] == refs[0] and refs[0] not in refs[682:696]
    # Earlier full-root reachability is supplied by the frozen independently checked certificate.
    local_edges = 0
    for row in (2, 1, 0):
        for phase in range(678, 696):
            state, target = tuple(paths[row][phase]), tuple(paths[row][phase+1])
            assert (prefixes[row][phase], target) in integer_columns(3507, state, prefixes[row+1][phase])
            local_edges += 1
    terminal = [normalized(paths[row][696]) for row in (2, 1, 0)]
    assert terminal == [(1, 0, 0, 1), (0, 0, 1, 871), (0, 0, 0, 826)]
    seed = [normalized(paths[row][683]) for row in (2, 1, 0)]
    assert seed == [(0, 0, 1, 3505), (0, 0, 1, 876), (0, 1, 0, 1317)]
    memory, height, timeline, switches = 1, -3, [], []
    for phase in range(683, 697):
        j, ref, outer = phase-681, refs[phase], paths[1][phase]
        c, d = ref[:2]
        r = ref[4]+d-c
        rho = normalized(outer)[-1]
        assert 2*rho == 2*r+memory+height*1753
        timeline.append(dict(relative_phase=j, reference_r=r, outer_rho=rho, memory=memory, height=height,
                             normalized_triple=[normalized(paths[row][phase]) for row in (2, 1, 0)]))
        if phase == 696:
            break
        D = refs[phase+1][1]
        K, epsilon = (1-3*d, 1-2*d) if j % 2 == 0 else (d-1, c+D-1)
        C = 3*1753+1-1753*d-r-c-D if j % 2 == 0 else 1753-1-r+(3*1753+2)*d
        output = prefixes[2][phase]
        assert (output-C) % 1753 == 0
        beta = (output-C)//1753
        assert beta in (0, 1)
        z = paths[1][phase+1][2]-outer[3]
        switches.append(z)
        memory, height = -memory+2*epsilon+4*z, 2*K+2*beta-height+4*z
    assert all(z == 0 for z in switches)
    assert (memory, height) == (-13, 1)
    assert all(1 <= t['outer_rho'] <= 3505 for t in timeline)
    assert timeline[8]['relative_phase'] == 10 and timeline[8]['normalized_triple'][2][2] == 0
    return dict(complete_root_predecessor_depth=3, first_root_relative_phase=15,
                phase_two_normalized_seed=seed, root_terminal_normalized_rows=terminal,
                full_root_reachability_imported_from_frozen_validation=True,
                affected_literal_raw_columns_verified=local_edges, double_tail_memory_timeline=timeline,
                double_tail_exceptional_switches=switches, final_outer_memory=-13,
                one_row_extinction_before_first_root_refuted=True,
                triple_predecessor_extinction_before_first_root_refuted=True)


def fourth_row_gap(data):
    record = data['empty_products'][2]
    assert (record['interval_length'], record['inverse_depth'], record['first_empty_phase']) == (1, 4, 692)
    rows, indices = record['row_states'], record['stack_rows']
    frontier = [tuple(tuple(rows[index]) for index in indices[node]) for node in record['layers'][691]]
    assert len(frontier) == 128 and not record['layers'][692]
    projected = sorted({tuple(normalized(row) for row in stack) for stack in frontier})
    assert len(projected) == 8
    expected = {((0,0,0,2740), (0,0,1,119), (0,1,1,580), (a,0,e,186))
                for a in (0,1) for e in (0,1)}
    expected |= {((0,0,1,2740), (0,1,1,1872), (0,1,1,1456), (a,0,e,624))
                 for a in (0,1) for e in (0,1)}
    assert set(projected) == expected
    required = record['required_output_word'][691]
    assert required == 4274
    branches = {}
    for stack in frontier:
        rho = normalized(stack[-1])[-1]
        branch = branches.setdefault(rho, dict(raw_stacks=0, pending=set(), triples=set(), offered=set()))
        branch['raw_stacks'] += 1
        branch['pending'].add(stack[-1][4])
        partial = [((), required)]
        for row in stack[:3]:
            partial = [(path+(symbol,), symbol) for path, output in partial
                       for symbol, _ in integer_columns(3507, row, output)]
        for path, output in partial:
            branch['triples'].add(path)
            branch['offered'].add(output)
            assert not integer_columns(3507, stack[-1], output)
    results = []
    for rho, row in sorted(branches.items()):
        capacity = max(row['pending'])+3506
        smallest = min(row['offered'])
        assert smallest > capacity
        results.append(dict(fourth_rho=rho, raw_stacks=row['raw_stacks'],
            fourth_pending_values=sorted(row['pending']), first_three_emitted_triples=sorted(row['triples']),
            offered_outputs=sorted(row['offered']), smallest_offered_output=smallest,
            largest_fourth_output_capacity=capacity, strict_output_gap=smallest-capacity))
    assert [(r['fourth_rho'], r['strict_output_gap']) for r in results] == [(186, 124), (624, 563)]
    return dict(absolute_source_boundary=691, relative_source_boundary=10,
                extinction_relative_boundary=11, required_P1_output=required,
                frozen_complete_frontier_raw_stacks=len(frontier), normalized_frontier=projected,
                newly_recomputed_transition_columns=1, branches=results,
                preceding_historical_frontiers_replayed=False,
                terminal_mechanism='Offered output exceeds pending digit plus the maximum low digit.')


def affine_survivor():
    m, base, domain = (256, 217), (512, 435), (22, None)
    phases = list(range(-3, 12))
    refs = [(32, 26), (448, 381), (128, 108), m, (0, 0)]
    refs += [plus(times(m, 2), (0, 2-3*2**(j-2))) if j % 2 == 0
             else (0, 3*2**(j-2)-2) for j in range(2, 12)]
    first = [(0, 0), (0, 1), (1, 0), (0, 0), (0, 0)]
    first += [(0, 1) if j % 2 == 0 else (1, 0) for j in range(2, 12)]
    reference_states = [(c, d, 1-c, 1-d, plus(r, (0, c-d))) for (c, d), r in zip(first, refs)]
    edges, stationary = [], []
    for index, phase in enumerate(phases[:-1]):
        stationary_output = plus(refs[index], refs[index+1])
        matches = [(x, allowed) for x, target, allowed in raw_columns(base, reference_states[index], stationary_output, domain)
                   if target == reference_states[index+1] and x == stationary_output]
        assert matches == [(stationary_output, domain)]
        stationary.append(dict(phase=phase, input_output=stationary_output))
        delta = -int(phase == 0)-int(phase+1 == 0)
        y = plus(stationary_output, times(m, delta))
        for row, (source, target) in enumerate(zip(AFFINE_PATH[index], AFFINE_PATH[index+1])):
            matches = [(x, allowed) for x, following, allowed in raw_columns(base, source, y, domain)
                       if following == target]
            assert len(matches) == 1 and matches[0][1] == domain
            x = matches[0][0]
            edges.append(dict(phase=phase, row_inner_to_outer=row, source=source, target=target,
                              input=x, output=y, complete_parameter_domain=domain))
            y = x
    assert len(edges) == 56 and len(stationary) == 14
    assert AFFINE_PATH[0] == ((0,0,1,1,refs[0]),)*3+((0,0,0,0,refs[0]),)
    assert pow(7021, 256, 1024) == 1 and pow(7021, 128, 1024) != 1
    assert 7021 % 1024 == 877 and (877-9)//4 == 217
    assert 7021**2 > 1024*22+877
    return dict(parameter='m=256*u+217, b=512*u+435, all integers u>=22', parameter_domain=domain,
                critical_relative_phases=phases, normalized_reference=refs, stack_path=AFFINE_PATH,
                stationary_reference_columns=stationary, verified_affine_raw_edges=edges,
                initial_state_in_complete_reset_superset=True,
                survivor_through_relative_boundary=11,
                root_reachability_of_incoming_stack_asserted=False,
                full_word_predecessor_survival_asserted=False, finite_center_realizability_asserted=False,
                arithmetic_family_intersection='N=7021^k, k=1 modulo 256, k>=257',
                fixed_four_row_window_extinction_from_reset_superset_refuted=True)


def main():
    preservation()
    prior = json.loads((ROOT/OLD_REPORT).read_text())
    assert prior['status'] == 'odd_higher_valuation_entries_independently_verified'
    assert prior['certificate_sha256'] == digest(OLD_CERTIFICATE)
    data = json.loads(gzip.decompress((ROOT/OLD_CERTIFICATE).read_bytes()))
    survivor = extract_root_survivor(data)
    gap = fourth_row_gap(data)
    affine = affine_survivor()
    sources = (BASELINE, NOTE, SCRIPT, OLD_CERTIFICATE, OLD_REPORT,
        'docs/odd-higher-valuation-entries.md', 'docs/odd-valuation-three-local-windows.md',
        'docs/odd-valuation-three-memory-window.md', 'docs/odd-pulse-lifted-memory.md',
        'docs/odd-higher-valuation-arithmetic-pulse-obstructions.md',
        'docs/odd-higher-valuation-arithmetic-pulse-obstructions-review.md',
        'scripts/validate_odd_single_critical_depth.py')
    result = dict(status='valuation_three_root_survivors_and_fourth_row_obstructions_verified',
        root_survivor=survivor, base3507_fourth_row_terminal_gap=gap, unbounded_four_row_local_survivor=affine,
        uniform_valuation_three_P1_extinction_asserted=False,
        uniform_fourth_predecessor_extinction_refuted_by_this_package=False,
        ordinary_lychrel_existence_asserted=False, historical_producers_or_test_suites_rerun=False,
        historical_full_product_frontiers_replayed=False, proof_assistant_formalization_asserted=False,
        baseline=BASELINE, baseline_sha256=BASELINE_SHA,
        preserved_non_overview_direct_bindings=2269, preserved_unique_non_overview_paths=2255,
        source_sha256={name:digest(name) for name in sources})
    preservation()
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status=result['status'], affected_literal_columns=54, frozen_terminal_stacks=128,
        fourth_row_gaps=[124,563], affine_survivor_raw_columns=56, affine_reference_columns=14)))


if __name__ == '__main__':
    main()
