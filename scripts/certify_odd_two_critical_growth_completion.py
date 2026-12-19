"""Save complete two-critical predecessor and short-center languages."""
from hashlib import sha256
from pathlib import Path
from collections import defaultdict
import gzip
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.critical_odd_growth import LanguageDAG
from lychrelf.odd_auxiliary_growth import inverse_edges, ROOTS
from lychrelf.odd_interval_pulses import interval_patterns
from scripts.validate_binary_guarded_returns import preserve

BASELINE = 'results/residual_pulse_checkpoint_verification.json'
BASELINE_SHA = 'b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84'
CERTIFICATE = 'results/odd_two_critical_growth_completion_certificate.json.gz'
BASES = (887, 3327, 4191)
SOURCES = (
    BASELINE, 'docs/odd-two-critical-growth-completion.md',
    'scripts/certify_odd_two_critical_growth_completion.py',
    'lychrelf/critical_odd_growth.py', 'lychrelf/odd_auxiliary_growth.py',
    'lychrelf/odd_interval_pulses.py', 'lychrelf/auxiliary_stationary_rays.py',
    'docs/odd-pulse-memory.md', 'docs/odd-pulse-family-extinction.md',
    'docs/odd-two-critical-reset.md', 'docs/odd-interval-centers.md',
    'docs/odd-single-critical-growth.md', 'docs/auxiliary-stationary-rays.md',
)


def clear():
    for method in ('union', 'difference', 'count', 'preimage', 'finite_preimage'):
        getattr(LanguageDAG, method).cache_clear()
    inverse_edges.cache_clear()


def packed(dag, roots):
    seen, work = {0, 1}, list(roots)
    while work:
        node = work.pop()
        if node not in seen:
            seen.add(node)
            work.extend(child for _, child in dag.nodes[node])
    kept = sorted(seen)
    mapping = {node: i for i, node in enumerate(kept)}
    nodes = [[(symbol, mapping[child]) for symbol, child in dag.nodes[node]] for node in kept]
    counts = [0, 1]
    for node in range(2, len(dag.nodes)):
        assert all(child < node for _, child in dag.nodes[node])
        counts.append(sum(counts[child] for _, child in dag.nodes[node]))
    return {'nodes': nodes, 'roots': [mapping[r] for r in roots],
            'word_counts': [counts[r] for r in roots]}


def pullback(dag, root, pairs, source_width=None):
    """Explicit postorder subset construction avoids Python C-stack limits."""
    initial = (tuple((state, root) for state in ROOTS), pairs)
    memo, pending, work = {}, {}, [(initial, False)]
    while work:
        key, expanded = work.pop()
        if key in memo:
            continue
        states, remaining = key
        if expanded:
            memo[key] = dag.node((symbol, memo[child]) for symbol, child in pending.pop(key).items())
            continue
        if remaining == 0:
            if source_width is None:
                memo[key] = int(any(node == 1 for _, node in states))
            elif source_width % 2 == 0:
                memo[key] = int(any(a == d and e == f and dict(dag.nodes[node]).get(p) == 1
                                   for (a, d, e, f, p), node in states))
            else:
                centers = set()
                for (a, d, e, f, p), node in states:
                    outputs = dict(dag.nodes[node])
                    for z in range(dag.base):
                        high, first = divmod(2*z+a, dag.base)
                        final, low = divmod(2*first+e, dag.base)
                        if (high, final) == (d, f) and outputs.get(low+p) == 1:
                            centers.add(z)
                memo[key] = dag.node((z, 1) for z in centers)
            continue
        options = defaultdict(set)
        for state, node in states:
            for output, child in dag.nodes[node]:
                for symbol, target in inverse_edges(dag.base, state, output):
                    options[symbol].add((target, child))
        children = {symbol: (tuple(sorted(states)), remaining-1)
                    for symbol, states in options.items()}
        pending[key] = children
        work.append((key, True))
        work.extend((child, False) for child in set(children.values()) if child not in memo)
    return memo[initial]


def control(base):
    data = interval_patterns(base)
    assert data['valuation_b_plus_5'] == 2 and len(data['critical_sites']) == 2
    pattern = data['patterns'][0]['intermediate_word']
    length = len(pattern)
    prefix_rows = []
    for row in data['patterns'][1:]:
        choices = list(row['interval_lengths'])
        depth = 3 if choices == [0, 1] else 2
        dag = LanguageDAG(base)
        roots = [dag.singleton(row['intermediate_word'])]
        for _ in range(depth):
            roots.append(pullback(dag, roots[-1], length))
        assert roots[-1] == 0, (base, choices)
        prefix_rows.append(dict(interval_lengths=choices, depth=depth, **packed(dag, roots)))
        clear()
    horizons = []
    for maps in range(1, 5):
        dag, node = LanguageDAG(base), 1
        width = 2*length-1+maps
        if width % 2:
            node = dag.node((digit, node) for digit in range(base))
        for _ in range(width//2-length):
            node = dag.node((symbol, node) for symbol in range(2*base-1))
        for symbol in reversed(pattern):
            node = dag.node(((symbol, node),))
        roots = [node]
        for source_width in range(width-1, 2*length-2, -1):
            node = pullback(dag, node, source_width//2, source_width)
            roots.append(node)
        assert node == 0, (base, maps)
        horizons.append(dict(maps=maps, source_width=2*length-1, **packed(dag, roots)))
        clear()
    return {'base': base, 'L': length, 'critical_sites': data['critical_sites'],
            'stationary_word': pattern, 'necessary_exclusions': prefix_rows,
            'short_source_horizons': horizons}


def main():
    sys.tracebacklimit = 8
    assert sha256((ROOT/BASELINE).read_bytes()).hexdigest() == BASELINE_SHA
    assert preserve(json.loads((ROOT/BASELINE).read_text())) == 2216
    controls = []
    for base in BASES:
        controls.append(control(base))
        print(json.dumps({'base': base, 'necessary_exclusions': 8, 'short_source_horizons': 4}), flush=True)
    data = {
        'schema': 'odd-two-critical-growth-completion-v1',
        'scope': 'Conditional unbounded growth deduction from complete first-pulse extinction; finite controls are not its proof.',
        'base_scope': 'Stationary-positive b>=51, two critical sites, v2(b+5)=2.',
        'premise': 'Complete first-site pulse superset extinct by J-1, all earlier histories included.',
        'minimum_initial_width': '2L', 'conditional_entry_bound': 3,
        'depth_theorem': 'S-depth>=d>=1 implies n>=2L+(2L-3)(d-1)',
        'arbitrary_auxiliary_termination_asserted': False,
        'ordinary_lychrel_construction_asserted': False,
        'finite_controls_used_as_unbounded_proof': False,
        'controls': controls,
        'source_sha256': {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES},
    }
    encoded = (json.dumps(data, separators=(',', ':'))+'\n').encode()
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(encoded, mtime=0))
    print(json.dumps({'certificate': CERTIFICATE, 'uncompressed_bytes': len(encoded),
                      'certificate_sha256': sha256((ROOT/CERTIFICATE).read_bytes()).hexdigest()}))


if __name__ == '__main__':
    main()
