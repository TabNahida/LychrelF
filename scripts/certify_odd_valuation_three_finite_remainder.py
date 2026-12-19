"""Exact adaptive four-row products on the omitted finite valuation-three band.

Every layer is reconstructed completely, then committed by a canonical digest.
The certificate is deliberately compact; its independent checker reconstructs
the same layers rather than trusting the producer's aggregate counts.
"""
from concurrent.futures import ProcessPoolExecutor
from functools import lru_cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.odd_single_critical_depth import (
    add, bounded, constant, insert, inverse_column, scale)
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-finite-remainder.md'
SCRIPT = 'scripts/certify_odd_valuation_three_finite_remainder.py'
CERTIFICATE = 'results/odd_valuation_three_finite_remainder_certificate.json'
MINIMUM_M, MAXIMUM_M = 25, 786425
MAXIMUM_BOUNDARY = 64


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    data = json.loads((ROOT/BASELINE).read_text())
    assert preserve(data) == 2300
    assert len(set(data['inherited_non_overview_files_sha256']) |
               set(data['new_files_sha256'])) == 2292


def serial_digest(value):
    return sha256(json.dumps(value, separators=(',', ':')).encode()).hexdigest()


def layer_record(boundary, graph):
    rows = [[reference, stack, domains]
            for (reference, stack), domains in sorted(graph.items())]
    return dict(relative_boundary=boundary, affine_states=len(rows),
                state_domain_records=sum(len(row[2]) for row in rows),
                canonical_layer_sha256=serial_digest(rows))


@lru_cache(None)
def columns(base, state, output, domain):
    return tuple(inverse_column(base, state, output, domain))


@lru_cache(None)
def reference_steps(m, reference, domain):
    """Keep every legal ordinary stationary successor and its exact domain."""
    base = add(scale(2, m), constant(1))
    c, d, pending = reference
    normalized = add(pending, constant(d-c))
    result = []
    for next_high in (0, 1):
        next_pending = add(scale(1+d, base), scale(-2, pending),
                           constant(-1+c-2*next_high))
        next_normalized = add(next_pending, constant(next_high-d))
        output = add(normalized, next_normalized)
        allowed = bounded(domain, next_pending, scale(2, m))
        if allowed is None:
            continue
        expression = next_pending if next_high == 0 else add(next_pending, scale(-1, m))
        allowed = bounded(allowed, expression, m)
        if allowed is None:
            continue
        source = (c, d, 1-c, 1-d, pending)
        target = (d, next_high, 1-d, 1-next_high, next_pending)
        for symbol, actual, final in columns(base, source, output, allowed):
            if symbol == output and actual == target:
                result.append(((d, next_high, next_pending), output, final))
    return tuple(result)


def remove_zero(domain, expression):
    """Separate the exact integer zero set of one affine expression."""
    lo, hi = domain
    slope, intercept = expression
    if slope == 0:
        return ([], domain) if intercept == 0 else ([domain], None)
    if -intercept % slope:
        return [domain], None
    parameter = -intercept//slope
    if not lo <= parameter <= hi:
        return [domain], None
    retained = ([(lo, parameter-1)] if lo < parameter else [])
    retained += ([(parameter+1, hi)] if parameter < hi else [])
    return retained, (parameter, parameter)


def canonicalize(reference, stack, domain):
    """At a singleton, equal numerical states must have equal keys."""
    if domain[0] != domain[1]:
        return reference, stack
    parameter = domain[0]
    def value(expression):
        return (0, expression[0]*parameter+expression[1])
    return ((*reference[:2], value(reference[2])),
            tuple((*row[:4], value(row[4])) for row in stack))


def build_case(residue):
    assert residue in range(1, 256, 8)
    m, base = (256, residue), (512, 2*residue+1)
    domain = (max(0, (MINIMUM_M-residue+255)//256), (MAXIMUM_M-residue)//256)
    reference = (0, 0, (32, (residue-9)//8))
    graph = {}
    for flags in product((0, 1), repeat=5):
        stack = tuple((0, 0, flags[-1] if row == 3 else 1, flags[row],
                       add(reference[2], constant(flags[row]-(flags[-1] if row == 3 else 1))))
                      for row in range(4))
        insert(graph, (reference, stack), domain)
    layers = [layer_record(-3, graph)]
    root_stops, critical_stops = {}, set()
    for phase in range(-3, MAXIMUM_BOUNDARY):
        following = {}
        for (reference, stack), domains in graph.items():
            for interval in domains:
                for target_reference, stationary_output, allowed in reference_steps(m, reference, interval):
                    output = add(stationary_output, scale(-int(phase == 0)-int(phase+1 == 0), m))
                    partial = [((), output, allowed)]
                    for source in stack:
                        partial = [(path+(target,), symbol, final)
                                   for path, wanted, part in partial
                                   for symbol, target, final in columns(base, source, wanted, part)]
                    for path, _, final in partial:
                        retained = [final]
                        kind = target_reference[:2]
                        if kind in ((0, 0), (1, 1)):
                            root_expression = (add(target_reference[2], constant(-1)) if kind == (0, 0)
                                               else add(target_reference[2], scale(-2, m), constant(1)))
                            retained, root = remove_zero(final, root_expression)
                            if root is not None:
                                for parameter in range(root[0], root[1]+1):
                                    key = (256*parameter+residue, phase+1, kind)
                                    specialized = tuple((*row[:4], row[4][0]*parameter+row[4][1]) for row in path)
                                    root_stops.setdefault(key, set()).add(specialized)
                        if phase+1 > 0 and kind in ((0, 0), (1, 1)):
                            after = []
                            for interval2 in retained:
                                kept, critical = remove_zero(interval2, add(target_reference[2], scale(-1, m)))
                                after += kept
                                if critical is not None:
                                    critical_stops.update((256*t+residue, phase+1, kind)
                                                          for t in range(critical[0], critical[1]+1))
                            retained = after
                        for interval2 in retained:
                            insert(following, canonicalize(target_reference, path, interval2), interval2)
        graph = following
        layers.append(layer_record(phase+1, graph))
        if not graph:
            break
        if columns.cache_info().currsize > 500000:
            columns.cache_clear()
    assert not graph, ('unresolved finite domain', residue, layers[-1])
    result = dict(residue=residue, parameter_domain=domain, layers=layers,
                  first_empty_unstopped_boundary=layers[-1]['relative_boundary'],
                  root_stops=[dict(m=key[0], relative_boundary=key[1], reference_carries=key[2],
                                   terminal_stacks=sorted(stacks)) for key, stacks in sorted(root_stops.items())],
                  later_critical_stops=[dict(m=m_value, relative_boundary=boundary, reference_carries=kind)
                                        for m_value, boundary, kind in sorted(critical_stops)])
    columns.cache_clear()
    reference_steps.cache_clear()
    return result


def arithmetic_control(m):
    """A literal modular orbit; no complete predecessor census is needed."""
    modulus, root = 4*m+9, 2*m+7
    orbit, seen, value = [], set(), root
    while value not in seen:
        seen.add(value)
        orbit.append(value)
        value = -2*value % modulus
    assert value == root
    return dict(m=m, base=2*m+1, modulus=modulus, orbit=orbit,
                trap_indices=[i for i, value in enumerate(orbit) if value in (m+2, 3*m+7)],
                critical_indices=[i for i, value in enumerate(orbit) if value in (m+3, 3*m+6)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    assert 1 <= args.workers <= 4
    preservation()
    cases = []
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        for case in executor.map(build_case, range(1, 256, 8)):
            cases.append(case)
            print(json.dumps(dict(residue=case['residue'], boundary=case['first_empty_unstopped_boundary'],
                                  root_stops=len(case['root_stops']))), flush=True)
    small_controls = [arithmetic_control(m) for m in (1, 9, 17)]
    root_controls = [arithmetic_control(m) for m in sorted(
        {stop['m'] for case in cases for stop in case['root_stops']})]
    assert all(control['trap_indices'] or len(control['critical_indices']) != 1
               for control in small_controls)
    qualifying_root_controls = [control for control in root_controls
                               if not control['trap_indices'] and len(control['critical_indices']) == 1]
    sources = (BASELINE, NOTE, SCRIPT, 'lychrelf/odd_single_critical_depth.py',
               'scripts/validate_binary_guarded_returns.py', 'docs/odd-valuation-three-local-windows.md',
               'docs/odd-valuation-three-four-row-cutoff.md', 'docs/auxiliary-stationary-rays.md')
    result = dict(schema='odd-valuation-three-finite-remainder-v1',
                  status='complete_adaptive_finite_band_products_reconstructed',
                  baseline=BASELINE, baseline_sha256=BASELINE_SHA,
                  preserved_non_overview_direct_bindings=2300, preserved_unique_non_overview_paths=2292,
                  parameter_scope='25<=m<=786425, m=1 modulo8; m=256*u+r, r=1,9,...,249',
                  depth=4, initial_relative_boundary=-3, cases=cases,
                  small_base_controls=small_controls, stopping_root_controls=root_controls,
                  qualifying_stopping_root_parameters=[control['m'] for control in qualifying_root_controls],
                  finite_band_single_critical_P1_fourth_predecessor_empty=False,
                  root_stops_are_complete_predecessor_witnesses=False,
                  ordinary_lychrel_construction_asserted=False,
                  all_width_growth_bound_asserted=False,
                  source_sha256={name: digest(name) for name in sources})
    preservation()
    (ROOT/CERTIFICATE).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(certificate=CERTIFICATE, sha256=digest(CERTIFICATE))))


if __name__ == '__main__':
    main()
