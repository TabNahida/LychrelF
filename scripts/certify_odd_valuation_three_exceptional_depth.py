"""A complete fourth predecessor and an empty fifth predecessor in base224691."""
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

BASELINE = 'results/valuation_three_uniform_checkpoint_verification.json'
BASELINE_SHA = '29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee'
NOTE = 'docs/odd-valuation-three-exceptional-depth.md'
SCRIPT = 'scripts/certify_odd_valuation_three_exceptional_depth.py'
CERTIFICATE = 'results/odd_valuation_three_exceptional_depth_certificate.json.gz'
M, BASE, MODULUS = 112345, 224691, 449389
CRITICAL_INDEX, RESET_INDEX, LENGTH = 74133, 74130, 74154


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


def preservation():
    assert digest(BASELINE) == BASELINE_SHA
    saved = json.loads((ROOT/BASELINE).read_text())
    assert preserve(saved) == 2300
    assert len(set(saved['inherited_non_overview_files_sha256']) | set(saved['new_files_sha256'])) == 2292


def reference(value):
    if 1 <= value <= M+1:
        return (1, 0, 0, 1, value-1)
    if M+3 <= value <= 2*M+3:
        return (1, 1, 0, 0, value-3)
    if 2*M+6 <= value <= 3*M+6:
        return (0, 0, 1, 1, value-2*M-6)
    if 3*M+8 <= value <= 4*M+8:
        return (0, 1, 1, 0, value-2*M-8)
    raise AssertionError(('nonordinary coordinate', value))


def root_data():
    orbit, seen, value = [], set(), 2*M+7
    while value not in seen:
        seen.add(value)
        orbit.append(value)
        value = -2*value % MODULUS
    assert value == 2*M+7 and len(orbit) == LENGTH
    assert not set(orbit) & {M+2, 3*M+7}
    assert [i for i, value in enumerate(orbit) if value in (M+3, 3*M+6)] == [CRITICAL_INDEX]
    refs = [reference(value) for value in orbit]+[reference(orbit[0])]
    stationary = [BASE*(1+row[1])-row[4]-1-target[1] for row, target in zip(refs, refs[1:])]
    return orbit, refs, stationary


def local_product(depth, refs, stationary):
    pending = (M-9)//8
    initial = set()
    for flags in product((0, 1), repeat=depth+1):
        initial.add(tuple((0, 0, flags[-1] if row == depth-1 else 1, flags[row],
                           pending-(flags[-1] if row == depth-1 else 1)+flags[row])
                          for row in range(depth)))
    layers, parents, outputs = [initial], [], []
    for index in range(RESET_INDEX, LENGTH):
        output = stationary[index]-M*int(index in (CRITICAL_INDEX-1, CRITICAL_INDEX))
        outputs.append(output)
        following = {}
        for stack in sorted(layers[-1]):
            partial = [((), (), output)]
            for row in stack:
                partial = [(path+(target,), symbols+(symbol,), symbol)
                           for path, symbols, wanted in partial
                           for symbol, target in inverse_edges(BASE, row, wanted)]
            for target, symbols, _ in partial:
                following.setdefault(target, (stack, symbols))
        parents.append(following)
        layers.append(set(following))
        if not following:
            break
    result = dict(depth=depth, outputs=outputs,
                  references=refs[RESET_INDEX:RESET_INDEX+len(layers)],
                  state_counts=[len(layer) for layer in layers],
                  layers=[sorted(layer) for layer in layers],
                  terminal_relative_boundary=-3+len(outputs))
    if layers[-1]:
        current = min(layers[-1])
        path, symbols = [current], []
        for parent in reversed(parents):
            current, edge = parent[current]
            path.append(current)
            symbols.append(edge)
        result['witness_path'] = list(reversed(path))
        result['witness_inputs'] = list(reversed(symbols))
    return result


def main():
    preservation()
    orbit, refs, stationary = root_data()
    fourth = local_product(4, refs, stationary)
    fifth = local_product(5, refs, stationary)
    assert fourth['state_counts'][-1] == 448 and fourth['terminal_relative_boundary'] == 21
    assert fifth['state_counts'][-1] == 0 and fifth['terminal_relative_boundary'] == 7
    overrides = {RESET_INDEX-1: (0, 0, 1, 0, 105323), RESET_INDEX: (0, 0, 0, 0, 14042)}
    assert fourth['witness_path'][0] == (refs[RESET_INDEX],)*3+(overrides[RESET_INDEX],)
    # Every earlier first-three-row prefix is the stationary fixed path.
    # The outer row needs only these two boundary-state changes.
    for index in range(RESET_INDEX):
        y = stationary[index]
        source, target = overrides.get(index, refs[index]), overrides.get(index+1, refs[index+1])
        x = y-M*int(index == RESET_INDEX-1)
        assert (x, target) in inverse_edges(BASE, source, y)
        assert (y, refs[index+1]) in inverse_edges(BASE, refs[index], y)
        if index % 4096 == 0:
            inverse_edges.cache_clear()
    sources = (BASELINE, NOTE, SCRIPT, 'lychrelf/odd_auxiliary_growth.py',
               'scripts/validate_binary_guarded_returns.py', 'docs/odd-valuation-three-local-windows.md',
               'docs/auxiliary-stationary-rays.md')
    result = dict(schema='odd-valuation-three-exceptional-depth-v1',
                  status='complete_fourth_predecessor_witness_and_empty_fifth_predecessor',
                  baseline=BASELINE, baseline_sha256=BASELINE_SHA,
                  preserved_non_overview_direct_bindings=2300, preserved_unique_non_overview_paths=2292,
                  m=M, base=BASE, modulus=MODULUS, pair_count=LENGTH,
                  critical_index=CRITICAL_INDEX, critical_class='A', reset_index=RESET_INDEX,
                  orbit_sha256=sha256(json.dumps(orbit, separators=(',', ':')).encode()).hexdigest(),
                  prefix=dict(length=RESET_INDEX, first_three_rows='stationary_raw_reference_path',
                              outer_row_default='stationary_raw_reference_path',
                              outer_boundary_overrides=[dict(index=index, state=state) for index, state in sorted(overrides.items())],
                              outer_input_overrides=[dict(index=RESET_INDEX-1, input=7021, output=119366)],
                              initial_four_rows=[refs[0]]*4),
                  fourth_product=fourth, fifth_product=fifth,
                  complete_P1_fourth_predecessor_nonempty=True,
                  complete_P1_fifth_predecessor_empty=True,
                  actual_finite_Q_chain_asserted=False, finite_center_closure_asserted=False,
                  ordinary_lychrel_construction_asserted=False,
                  source_sha256={name: digest(name) for name in sources})
    preservation()
    payload = json.dumps(result, sort_keys=True, separators=(',', ':')).encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(payload, mtime=0))
    print(json.dumps(dict(certificate=CERTIFICATE, sha256=digest(CERTIFICATE),
                         fourth_terminal_stacks=448, fifth_empty_boundary=7, uncompressed_bytes=len(payload))))


if __name__ == '__main__':
    main()
