"""Exact unbounded local products for valuation-three interval lengths 2 and 3."""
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

BASELINE = 'results/complete_pulse_checkpoint_verification.json'
BASELINE_SHA = '25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5'
CERTIFICATE = 'results/odd_valuation_three_local_windows_certificate.json.gz'
SOURCES = (
    BASELINE,
    'docs/odd-valuation-three-local-windows.md',
    'scripts/certify_odd_valuation_three_local_windows.py',
    'lychrelf/odd_single_critical_depth.py',
    'docs/odd-single-critical-depth.md',
    'docs/odd-higher-valuation-entries.md',
    'docs/odd-interval-pulses.md',
    'docs/odd-pulse-memory.md',
    'docs/odd-noncritical-growth.md',
    'docs/auxiliary-stationary-rays.md',
    'scripts/validate_binary_guarded_returns.py',
)
DOMAIN = (3, None)
M, BASE = (8, 1), (16, 3)
REFERENCES = ((1, -1), (14, 3), (4, 0), M, (0, 0),
              (16, 1), (0, 4), (16, -8), (0, 22))
SURVIVOR = (
    ((0, 0, 1, 1, (1, -1)), (0, 0, 0, 0, (1, -1))),
    ((0, 0, 1, 1, (6, 2)), (0, 1, 0, 0, (10, 3))),
    ((0, 1, 1, 1, (12, 1)), (1, 0, 0, 0, (4, -2))),
    ((0, 1, 1, 1, (0, 0)), (0, 1, 0, 0, (12, 4))),
    ((1, 0, 1, 1, (0, 0)), (1, 0, 0, 0, (12, 0))),
    ((0, 0, 1, 1, (16, 1)), (0, 0, 0, 0, (4, 1))),
    ((0, 0, 1, 0, (0, 3)), (0, 0, 0, 0, (4, 2))),
    ((0, 0, 0, 1, (16, -7)), (0, 0, 0, 0, (4, -6))),
    ((0, 0, 1, 0, (0, 21)), (0, 0, 0, 0, (4, 18))),
)


def heights(length):
    values = [0]*len(REFERENCES)
    for phase in range(4-length, 4):
        values[phase] = -(-1)**(3-phase)
    return values


def output_at(phase, length):
    h = heights(length)
    return add(REFERENCES[phase], REFERENCES[phase+1], scale(h[phase]+h[phase+1], M))


def initial_graph(depth):
    graph = {}
    for flags in product((0, 1), repeat=depth+1):
        stack = []
        for row in range(depth):
            e = flags[-1] if row == depth-1 else 1
            f = flags[row]
            stack.append((0, 0, e, f, add(REFERENCES[0], constant(f-e))))
        insert(graph, tuple(stack), DOMAIN)
    return graph


def local_case(depth, length, columns, require_empty=True):
    graph = initial_graph(depth)
    layers = [graph]
    for phase in range(columns):
        following = {}
        for stack, domains in graph.items():
            for domain in domains:
                for target, allowed in pull_stack(BASE, stack, output_at(phase, length), domain):
                    insert(following, target, allowed)
        graph = following
        layers.append(graph)
    assert bool(graph) != require_empty
    return {
        'inverse_rows': depth, 'interval_length': length,
        'start_phase_relative_to_critical': -3,
        'final_boundary_relative_to_critical': columns-3,
        'final_layer_empty': require_empty,
        'parameter_domain': DOMAIN,
        'reference_normalized': REFERENCES[:columns+1],
        'heights': heights(length)[:columns+1],
        'state_domain_counts': [sum(map(len, layer.values())) for layer in layers],
        'layers': [[{'stack': stack, 'domains': domains}
                    for stack, domains in sorted(layer.items())] for layer in layers],
    }


def build():
    for phase, (source, target) in enumerate(zip(SURVIVOR, SURVIVOR[1:])):
        assert (target, DOMAIN) in list(pull_stack(BASE, source, output_at(phase, 3), DOMAIN))
    return {
        'schema': 'odd-valuation-three-local-windows-v1',
        'parameter_scope': 'm=8*t+1, every integer t>=3; b=2*m+1',
        'base_scope': 'Stationary-positive odd b>=51, v2(b+5)=3.',
        'reset_scope': 'The first critical site in spatial order, or a boundary satisfying the stated reset superset.',
        'single_critical_conclusion': 'Pre^2(P2)=empty and Pre^3(P3)=empty.',
        'two_critical_first_site_conclusion': 'Pre^2(P_(2,ell2))=empty and Pre^3(P_(3,ell2))=empty for every ell2 in 0..3.',
        'uniform_entry_bound_asserted': False,
        'all_width_growth_bound_asserted': False,
        'P1_extinction_asserted': False,
        'length_one_inner_row_deletion_exact_on_interior_tail': True,
        'ordinary_lychrel_existence_asserted': False,
        'cases': [local_case(2, 2, 8), local_case(3, 3, 6)],
        'length_one_seed_cases': [local_case(2, 1, 5, False), local_case(3, 1, 5, False)],
        'length_three_double_local_survivor': {
            'parameter_domain': DOMAIN, 'phases': list(range(-3, 6)),
            'reference_normalized': REFERENCES,
            'heights': heights(3), 'stack_path': SURVIVOR,
            'complete_root_reachability_asserted': False,
            'indefinite_survival_asserted': False,
        },
    }


def main():
    baseline = (ROOT/BASELINE).read_bytes()
    assert sha256(baseline).hexdigest() == BASELINE_SHA
    assert preserve(json.loads(baseline)) == 2242
    data = build()
    data['baseline'] = BASELINE
    data['baseline_sha256'] = BASELINE_SHA
    data['preserved_non_overview_direct_bindings'] = 2242
    data['source_sha256'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES}
    payload = json.dumps(data, sort_keys=True, separators=(',', ':')).encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(payload, mtime=0))
    assert preserve(json.loads(baseline)) == 2242
    print(json.dumps({'certificate': CERTIFICATE,
                      'state_domain_counts': [case['state_domain_counts'] for case in data['cases']],
                      'uncompressed_bytes': len(payload)}))


if __name__ == '__main__':
    main()
