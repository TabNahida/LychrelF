"""Certify the exact minimum retained width and new literal base-3507 entry."""
from hashlib import sha256
from pathlib import Path
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.auxiliary_stationary_rays import q_step, root_cycle
from lychrelf.critical_odd_growth import LanguageDAG
from scripts.certify_odd_two_critical_growth_completion import clear, packed, pullback
from scripts.validate_binary_guarded_returns import preserve

BASE = 3507
BASELINE = 'results/complete_pulse_checkpoint_verification.json'
BASELINE_SHA = '25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5'
CERTIFICATE = 'results/odd_higher_valuation_short_entry_certificate.json.gz'
SOURCES = (
    BASELINE, 'docs/odd-higher-valuation-short-entry.md',
    'scripts/certify_odd_higher_valuation_short_entry.py',
    'scripts/certify_odd_two_critical_growth_completion.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/auxiliary_stationary_rays.py', 'docs/auxiliary-stationary-rays.md',
    'docs/odd-higher-valuation-entries.md', 'docs/odd-interval-pulses.md',
    'docs/odd-interval-centers.md',
    'results/odd_higher_valuation_entries_certificate.json.gz',
    'results/odd_higher_valuation_entries_validation.json',
)


def target(dag, pattern, width):
    node = 1
    if width % 2:
        node = dag.node((z, node) for z in range(BASE))
    for _ in range(width//2-len(pattern)):
        node = dag.node((x, node) for x in range(2*BASE-1))
    for symbol in reversed(pattern):
        node = dag.node(((symbol, node),))
    return node


def language(pattern, target_width, minimum_width):
    dag = LanguageDAG(BASE)
    roots = [target(dag, pattern, target_width)]
    widths = list(range(target_width, minimum_width-1, -1))
    for width in widths[1:]:
        roots.append(pullback(dag, roots[-1], width//2, width))
    return dag, roots, {'widths': widths, **packed(dag, roots)}


def first_word(dag, node):
    result = []
    while node > 1:
        symbol, node = dag.nodes[node][0]
        result.append(symbol)
    assert node == 1
    return result


def literal_witness(radial, pattern):
    pairs, center = radial[:-1], radial[-1:]
    low = [max(0, x-(BASE-1)) for x in pairs]
    high = [x-y for x, y in zip(pairs, low)]
    digits = low+center+high[::-1]
    assert len(digits) == 1391 and digits[-1] != 0
    value = sum(x*BASE**j for j, x in enumerate(digits))
    width, stages, flags = len(digits), [], []
    for time in range(5):
        remaining, word = value, []
        for _ in range(width):
            remaining, digit = divmod(remaining, BASE)
            word.append(digit)
        assert remaining == 0
        stages.append(word)
        flags.append(width >= 2*len(pattern) and
                     [word[j]+word[-j-1] for j in range(len(pattern))] == pattern)
        if time < 4:
            step = q_step(value, width, BASE)
            assert step is not None
            value, width = step
    assert flags == [False]*4+[True]
    return {'source_radial_word': radial, 'initial_width': 1391,
            'initial_leading_digit': digits[-1], 'literal_digits': stages,
            'stationary_prefix_flags': flags, 'first_entry_time': 4}


def main():
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2242
    walk = root_cycle(BASE)
    pattern = [r['input_symbol'] for r in walk]
    assert len(pattern) == 696
    assert [j for j, r in enumerate(walk) if r['second_sum'] == BASE-1] == [681]
    dag, roots, minimum = language(pattern, 1395, 1390)
    assert roots[-2] and roots[-1] == 0
    witness = literal_witness(first_word(dag, roots[-2]), pattern)
    clear()
    short = []
    for horizon in (1, 2, 3):
        dag, roots, row = language(pattern, 1391+horizon, 1391)
        assert roots[-1] == 0
        short.append({'horizon': horizon, **row})
        clear()
    data = {
        'schema': 'odd-higher-valuation-short-entry-v1', 'base': BASE, 'L': 696,
        'valuation_b_plus_5': 3, 'critical_sites': [681],
        'minimum_initial_retained_width': 1391, 'conditional_entry_bound_all_widths': 4,
        'depth_bound': 'S-depth>=d>=1 implies n>=1391+1388(d-1)',
        'all_defined_times_including_zero': True,
        'loss_and_recovery_excluded': True, 'mixed_positive_S_growth_cycles_excluded': True,
        'uniform_valuation_three_theorem_asserted': False,
        'arbitrary_auxiliary_termination_asserted': False,
        'ordinary_lychrel_construction_asserted': False,
        'stationary_word': pattern, 'minimum_width_languages': minimum,
        'short_horizon_controls': short, 'literal_witness': witness,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES},
    }
    encoded = (json.dumps(data, separators=(',', ':'))+'\n').encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(encoded, mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'uncompressed_bytes': len(encoded),
                      'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest(),
                      'minimum_initial_width': 1391, 'literal_first_entry': 4,
                      'source_bindings': len(SOURCES)}))


if __name__ == '__main__':
    main()
