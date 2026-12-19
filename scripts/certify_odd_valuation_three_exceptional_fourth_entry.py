"""Complete local Pre3(P1) tail and exact horizon-four center obstruction."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_auxiliary_growth import inverse_edges
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_five_row_checkpoint_verification.json'
BASELINE_SHA = 'cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439'
NOTE = 'docs/odd-valuation-three-exceptional-fourth-entry.md'
SCRIPT = 'scripts/certify_odd_valuation_three_exceptional_fourth_entry.py'
CERTIFICATE = 'results/odd_valuation_three_exceptional_fourth_entry_certificate.json.gz'
M, BASE, MODULUS = 112345, 224691, 449389
PAIR_COUNT, CRITICAL_INDEX, RESET_INDEX = 74154, 74133, 74130


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2346
    assert len(set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])) == 2331


def reference(value):
    if 1 <= value <= M+1:
        return (1, 0, value-1)
    if M+3 <= value <= 2*M+3:
        return (1, 1, value-3)
    if 2*M+6 <= value <= 3*M+6:
        return (0, 0, value-2*M-6)
    if 3*M+8 <= value <= 4*M+8:
        return (0, 1, value-2*M-8)
    raise AssertionError(('nonordinary reference', value))


def gates(source, target, symbols):
    a, d, e, f, pending = target[0]
    g, G, h, H, center = target[1]
    A, D, E, F, _ = source[2]
    outer = symbols[2] % 2 == 0 and target[2][:4] == (D, A, F, E)
    middle = g == G and h == H
    first_center = 2*center+a-BASE*(1-a)
    inner = (a+d == 1 and pending == 1-e+f and first_center % 2 == 1
             and 1 <= first_center <= 2*M-1 and f == int(first_center >= M)
             and (first_center != M or e == 1))
    return outer, middle, inner


def build():
    pending = (M-9)//8
    current = set()
    for flags in product((0, 1), repeat=4):
        current.add(tuple((0, 0, flags[-1] if row == 2 else 1, flags[row],
                           pending-(flags[-1] if row == 2 else 1)+flags[row]) for row in range(3)))
    layers = [current]
    value = pending+2*M+6
    references, coordinates, outputs, last_edges = [reference(value)], [value], [], []
    for phase in range(-3, 21):
        next_value = -2*value % MODULUS
        source_reference, target_reference = reference(value), reference(next_value)
        c, d, k = source_reference
        C, D, K = target_reference
        output = k+d-c+K+D-C-M*int(phase in (-1, 0))
        following = set()
        for stack in sorted(current):
            partial = [((), (), output)]
            for row in stack:
                partial = [(path+(target,), symbols+(symbol,), symbol)
                           for path, symbols, wanted in partial
                           for symbol, target in inverse_edges(BASE, row, wanted)]
            for target, symbols, _ in partial:
                following.add(target)
                if phase == 20:
                    last_edges.append(dict(source=stack, target=target, inputs=symbols,
                                           gates=gates(stack, target, symbols)))
        current = following
        layers.append(current)
        references.append(target_reference)
        coordinates.append(next_value)
        outputs.append(output)
        value = next_value
    assert references[-1] == (0, 0, 1)
    counts = [len(layer) for layer in layers]
    assert counts == [16,64,144,40,72,48,48,48,96,192,48,48,96,192,48,48,96,192,48,96,144,144,160,240,320]
    joint = {}
    for edge in last_edges:
        key = ''.join(str(int(bit)) for bit in edge['gates'])
        joint[key] = joint.get(key, 0)+1
    assert joint == {'000': 468, '100': 60, '001': 112, '010': 260, '110': 28}
    closed = {stack for stack in current if stack[1][0] == stack[1][1] and stack[1][2] == stack[1][3]}
    assert len(closed) == 96
    assert {stack[0][:2] for stack in closed} == {(1, 0)}
    assert {stack[1][4] for stack in closed} == {168506}
    assert 2*168506+1 == 337013 > BASE-1
    return dict(references=references, coordinates=coordinates, outputs=outputs,
                layers=[sorted(layer) for layer in layers], state_counts=counts,
                last_edges=last_edges, joint_gate_edge_counts=joint,
                gate_order=['outer_reflection_and_even_input', 'middle_empty_center', 'inner_exact_two_map_center_filter'],
                middle_closed_terminal_stacks=len(closed), middle_closed_inner_first_carries=[1, 0],
                middle_closed_center_digit=168506, required_first_center_digit=337013,
                largest_legal_digit=BASE-1, strict_digit_excess=112323)


def main():
    preservation()
    product_data = build()
    sources = (BASELINE, NOTE, SCRIPT, 'lychrelf/odd_auxiliary_growth.py',
               'scripts/validate_binary_guarded_returns.py', 'docs/odd-valuation-three-local-windows.md',
               'docs/odd-valuation-three-fourth-entry-center-filter.md',
               'docs/odd-valuation-three-fourth-entry-center-filter-review.md',
               'docs/odd-valuation-three-exceptional-depth.md',
               'results/odd_valuation_three_exceptional_depth_validation.json',
               'docs/odd-higher-valuation-short-entry-review.md')
    result = dict(schema='odd-valuation-three-exceptional-fourth-entry-v1',
                  status='complete_reset_superset_horizon_four_center_gate_empty',
                  baseline=BASELINE, baseline_sha256=BASELINE_SHA,
                  preserved_non_overview_direct_bindings=2346, preserved_unique_non_overview_paths=2331,
                  base=BASE, m=M, modulus=MODULUS, pair_count=PAIR_COUNT,
                  critical_index=CRITICAL_INDEX, reset_index=RESET_INDEX,
                  source_width=2*PAIR_COUNT-1, exact_entry_horizon=4, product=product_data,
                  complete_last_edges=len(product_data['last_edges']), accepted_last_edges=0,
                  reset_superset_root_reachability_needed=False,
                  global_D4_prefix_exclusion_assumed=False,
                  short_boundary_all_entry_horizons_decided=False,
                  one_actual_pullback=dict(source_width=2*PAIR_COUNT-2, exact_entry_horizon=5,
                                           empty_by_preimage_of_empty_horizon_four_language=True,
                                           new_preimage_search_required=False),
                  actual_finite_witness_constructed=False, ordinary_lychrel_construction_asserted=False,
                  source_sha256={name: digest(name) for name in sources})
    preservation()
    payload = json.dumps(result, sort_keys=True, separators=(',', ':')).encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps(dict(certificate=CERTIFICATE, sha256=digest(CERTIFICATE),
                         terminal_stacks=320, last_edges=result['complete_last_edges'],
                         accepted_last_edges=0, strict_digit_excess=112323)))


if __name__ == '__main__':
    main()
