"""Complete affine P1 inverse products on every sufficiently large nu=3 base.

The parameter domain is unbounded. No sampled base substitutes for it.
"""
from hashlib import sha256
from itertools import product
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_single_critical_depth import add, constant, insert, pull_stack, scale
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_selective_checkpoint_verification.json'
BASELINE_SHA = 'cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f'
NOTE = 'docs/odd-valuation-three-four-row-cutoff.md'
SCRIPT = 'scripts/certify_odd_valuation_three_four_row_cutoff.py'
CERTIFICATE = 'results/odd_valuation_three_four_row_cutoff_certificate.json.gz'
DOMAIN = (3072, None)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def reference(residue, phase):
    m = (256, residue)
    if phase < 2:
        return ((32, (residue-9)//8), (448, (7*residue+5)//4),
                (128, (residue-1)//2), m, (0, 0))[phase+3]
    magnitude = 3*2**(phase-2)
    return add(scale(2, m), constant(2-magnitude)) if phase % 2 == 0 else constant(magnitude-2)


def build_case(residue):
    m, base = (256, residue), (512, 2*residue+1)
    graph = {}
    for flags in product((0, 1), repeat=5):
        stack = []
        for row in range(4):
            e = flags[-1] if row == 3 else 1
            f = flags[row]
            stack.append((0, 0, e, f, add(reference(residue, -3), constant(f-e))))
        insert(graph, tuple(stack), DOMAIN)
    layers = [graph]
    outputs = []
    for phase in range(-3, 19):
        y = add(reference(residue, phase), reference(residue, phase+1),
                scale(-int(phase == 0)-int(phase+1 == 0), m))
        outputs.append(y)
        following = {}
        for stack, domains in graph.items():
            for domain in domains:
                for target, allowed in pull_stack(base, stack, y, domain):
                    insert(following, target, allowed)
        graph = following
        layers.append(graph)
    assert not layers[-1]
    assert all(layers[:-1]), residue
    return {'residue': residue, 'm': m, 'base': base, 'parameter_domain': DOMAIN,
            'references': [reference(residue, j) for j in range(-3, 20)],
            'outputs': outputs, 'first_empty_relative_boundary': 19,
            'state_domain_counts': [sum(map(len, layer.values())) for layer in layers],
            'layers': [[{'stack': stack, 'domains': domains} for stack, domains in sorted(layer.items())]
                       for layer in layers]}


def main():
    assert digest(BASELINE) == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2281
    cases = []
    for residue in range(1, 256, 8):
        case = build_case(residue)
        cases.append(case)
        print(json.dumps({'residue': residue, 'first_empty_boundary': 19,
                          'state_domain_records': sum(case['state_domain_counts'])}), flush=True)
    sources = (BASELINE, NOTE, SCRIPT, 'lychrelf/odd_single_critical_depth.py',
        'docs/odd-valuation-three-local-windows.md', 'docs/odd-noncritical-growth.md',
        'docs/odd-interval-pulses.md', 'docs/odd-valuation-three-terminal-row-obstruction.md',
        'scripts/validate_binary_guarded_returns.py')
    result = {'schema': 'odd-valuation-three-four-row-cutoff-v1',
        'status': 'complete_unbounded_four_row_products_empty_at_relative_boundary19',
        'baseline': BASELINE, 'baseline_sha256': BASELINE_SHA,
        'preserved_non_overview_direct_bindings': 2281,
        'parameter_scope': 'm=256*u+r, r=1,9,...,249, all integers u>=3072',
        'equivalent_m_scope': 'm>=786433 and m=1 modulo8',
        'root_theorem_scope': 'Stationary-positive odd b=2m+1 with exactly one critical site and v2(b+5)=3.',
        'unrestricted_P1_fourth_predecessor_empty': True,
        'unrestricted_five_edge_chain_penultimate_S': True,
        'conditional_first_entry_bound_from_width_at_least_2L': 4,
        'minimum_initial_width_asserted': False,
        'all_width_growth_bound_asserted': False,
        'arbitrary_auxiliary_termination_asserted': False,
        'new_ordinary_lychrel_construction_asserted': False,
        'all_reset_stacks_claimed_root_reachable': False,
        'separate_mathematical_review_asserted_by_producer': False,
        'cases': cases,
        'summary': {'unbounded_residue_cases': 32, 'inverse_rows': 4,
                    'columns_per_case': 22, 'layers_per_case': 23,
                    'state_domain_records': sum(sum(c['state_domain_counts']) for c in cases)},
        'source_sha256': {name: digest(name) for name in sources}}
    payload = json.dumps(result, sort_keys=True, separators=(',', ':')).encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(payload, mtime=0))
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2281
    print(json.dumps({'certificate': CERTIFICATE, 'sha256': digest(CERTIFICATE),
                      'summary': result['summary'], 'uncompressed_bytes': len(payload)}))


if __name__ == '__main__':
    main()
