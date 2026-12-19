"""Independently verify the complete image-conditioned backward interface.

Forward columns enumerate all Boolean carries. Inverse columns enumerate
literal high digits using the frozen independent image recognizer.
"""
from functools import lru_cache
import gzip
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_base122_center_images import I, J, closes, digits, inverse_column, literal, radial, walk

CHECKPOINT = 'results/twisted_checkpoint_verification.json'
CHECKPOINT_SHA = '83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3'
CERTIFICATE = 'results/base122_padding_rank_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'docs/base122-padding-rank.md',
    'lychrelf/base122_padding_rank.py', 'scripts/certify_base122_padding_rank.py',
    'scripts/validate_base122_padding_rank.py', 'tests/test_base122_padding_rank.py',
    'lychrelf/base122_center_images.py', 'lychrelf/base122_recurrent_centers.py',
    'lychrelf/stationary_plateau_buffers.py', 'scripts/validate_base122_center_images.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/base122-center-images.md', 'docs/base122-recurrent-centers.md',
    'docs/compatible-higher-periods.md', 'results/base122_center_images_certificate.json.gz',
    'results/base122_center_images_validation.json', 'results/base122_recurrent_centers_certificate.json.gz',
    'results/base122_recurrent_centers_validation.json'}
P = (199, 109, 129, 116)
ROOTS = ((1, 1, 0, 0, 9), (1, 1, 0, 1, 10))


def freeze(value):
    return tuple(map(freeze, value)) if isinstance(value, list) else value


@lru_cache(None)
def forward_columns(state, symbol):
    a, d, e, f, pending = state
    result = []
    for A, D, E, F in product((0, 1), repeat=4):
        u, v = symbol+a-122*A, symbol+D-122*d
        low, high = u+v+e-122*E, u+v+F-122*f
        if all(0 <= digit <= 121 for digit in (u, v, low, high)):
            result.append((242-low-pending, (A, D, E, F, high)))
    return tuple(result)


def verify_prefixes(records):
    assert len(records) == 4
    paths, counts = {((), root, root) for root in ROOTS}, []
    for depth, (target, saved) in enumerate(zip(P, records), 1):
        following = set()
        for word, root, state in paths:
            for symbol in range(243):
                for out, inner in forward_columns(state, symbol):
                    if out == target:
                        following.add((word+(symbol,), root, inner))
        paths = following
        expected, compatible = [], []
        for word, root, inner in sorted(paths):
            frontier = walk(I, word)
            expected.append({'source_prefix': list(word), 'outer_root': list(root),
                             'inner_state': list(inner),
                             'residual_image_frontier': [list(q) for q in sorted(frontier)]})
            if frontier:
                compatible.append((word, root, inner))
        assert saved == {'depth': depth, 'all_paths': expected}
        words = {row[0] for row in paths}
        live_words = {row[0] for row in compatible}
        counts.append([len(paths), len(words), len(compatible), len(live_words)])
        if depth >= 2:
            assert live_words == {P[:depth]}
    assert counts == [[4, 2, 4, 2], [8, 4, 2, 1], [16, 8, 2, 1], [32, 16, 2, 1]]
    assert set(compatible) == {
        (P, ROOTS[1], (0, 0, 1, 0, 111)), (P, ROOTS[1], (0, 0, 1, 1, 112))}
    return counts


def verify_membership_interface(data):
    states, layers = I, [tuple(sorted(I))]
    for symbol in P:
        states = walk(states, (symbol,))
        layers.append(tuple(sorted(states)))
    assert freeze(data['residual_padding_layers']) == tuple(layers)
    assert states == J
    complemented = tuple(sorted(tuple(1-v for v in q[:4])+(121-q[4],) for q in states))
    assert freeze(data['complemented_padding_frontier']) == complemented == tuple(sorted(I))


def inverse_options(q, symbol):
    if q is None:
        return [((0, f, 1, 1, 242-symbol-9-f), None) for f in (0, 1)
                if 0 <= 242-symbol-9-f < 122]
    result = []
    for high in range(122):
        low = 242-symbol-high
        if 0 <= low < 122:
            result.extend((carries+(low,), source) for carries, source in inverse_column(q, high))
    return result


def number(word):
    return [sum(d*122**i for i, d in enumerate(word)), len(word)]


@lru_cache(None)
def member(pairs, middle=None):
    return any(closes(q, middle) for q in walk(I, pairs))


def verify_boundary(data):
    saved = data['width_seven_boundary_preimages']
    paths, layers = {(None, ())}, []
    for symbol in P:
        paths = {(target, source+(() if pair is None else (pair,)))
                 for q, source in paths for target, pair in inverse_options(q, symbol)}
        layers.append(tuple(sorted(paths)))
    assert freeze(saved['inverse_layers']) == tuple(layers)
    sources = set()
    for (alpha, beta, a, c, pending), pairs in paths:
        for central in range(122):
            h = 2*central+a-122*c
            if 0 <= h < 122 and 2*h+alpha-122*beta == pending:
                sources.add((pairs, central))
    assert sources == {((138, 171, 6), 89), ((138, 171, 67), 28),
                       ((199, 49, 7), 28), ((199, 49, 67), 89)}
    records = []
    for pairs, middle in sorted(sources):
        source = digits(pairs, middle)
        output = literal(source)
        assert radial(output) == (P, None)
        frontier = walk(I, pairs)
        assert not frontier and not member(pairs, middle)
        records.append({'pairs': list(pairs), 'middle': middle, 'source': number(source),
                        'output': number(output), 'belongs_to_L': False,
                        'source_frontier': []})
    assert saved['sources'] == records
    controls = []
    for middle in range(122):
        output = literal(digits(P[:3], middle))
        assert output is not None and radial(output)[0] != P
        controls.append({'middle': middle, 'output_pairs': list(radial(output)[0])})
    assert data['width_seven_P3_controls'] == controls
    # Algebraic central obstruction: 226-4m+121f=116 has no integer solution.
    assert all((110+121*f) % 4 != 0 for f in (0, 1))
    return 4


def rank(pairs):
    """Compare alternating full prefixes directly; no iterative stripping."""
    expected, count = (), 0
    for length in range(1, len(pairs)//4+1):
        expected += P if length % 2 else tuple(242-s for s in P)
        if tuple(pairs[:4*length]) != expected:
            break
        count = length
    return count


def twist(pairs, middle, blocks):
    prefix = tuple(s for block in range(blocks) for s in (P if block % 2 == 0 else tuple(242-s for s in P)))
    return prefix+tuple(242-s if blocks % 2 else s for s in pairs), \
        (121-middle if blocks % 2 and middle is not None else middle)


def verify_controls(saved):
    records = []
    for width in range(4):
        sources = [((), None)] if width == 0 else ([((), d) for d in range(122)] if width == 1
                   else [((s,), None) for s in range(243)] if width == 2
                   else [((s,), d) for d in range(122) for s in range(243)])
        total = members = defined = checked = 0
        for pairs, middle in sources:
            accepted = member(pairs, middle)
            members += accepted
            for blocks in range(4):
                word, mid = twist(pairs, middle, blocks)
                assert member(word, mid) == accepted
                total += 1
                output = literal(digits(word, mid))
                if output is None:
                    continue
                defined += 1
                out_pairs, out_middle = radial(output)
                assert member(out_pairs, out_middle)
                if accepted:
                    assert rank(out_pairs) <= rank(word)
                    checked += 1
        records.append({'width': width, 'radial_sources': len(sources), 'L_members': members,
                        'padding_exponents': [0, 1, 2, 3], 'membership_checks': total,
                        'defined_map_image_checks': defined, 'rank_checks': checked})
    assert saved == records
    assert [r['L_members'] for r in records] == [1, 1, 122, 122]
    return {'membership_checks': sum(r['membership_checks'] for r in records),
            'defined_map_image_checks': sum(r['defined_map_image_checks'] for r in records),
            'rank_checks': sum(r['rank_checks'] for r in records)}


def verify_loss_witness(saved):
    word = digits(*twist((), None, 1))
    records = []
    for _ in range(6):
        pairs, middle = radial(word)
        records.append({'state': number(word), 'pairs': list(pairs), 'middle': middle,
                        'padding_depth': rank(pairs), 'belongs_to_L': member(pairs, middle)})
        word = literal(word)
        assert word is not None
    assert saved == records
    assert [r['padding_depth'] for r in records] == [1, 1, 1, 1, 1, 0]
    assert all(r['belongs_to_L'] for r in records)


def check_scope(data):
    for field in ('all_actual_broad_outputs_belong_to_L', 'L_membership_unchanged_by_positive_padding',
                  'backward_padding_rigidity_on_L', 'padding_rank_nonincreasing_on_L',
                  'positive_half_block_edges_decrease_rank_by_block_count',
                  'all_positive_half_block_return_cycles_excluded', 'exceptional_modular_block_counts_included'):
        assert data[field] is True
    for field in ('all_broad_orbits_terminate_asserted', 'all_narrow_orbits_terminate_asserted',
                  'all_self_similarity_mechanisms_excluded_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[field] is False


def validate(data):
    assert data['schema'] == 'base122-padding-rank-v1' and data['base'] == 122
    assert freeze(data['half_block']) == P
    assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert data['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3214
    assert set(data['source_hashes']) == BOUND_FILES
    for name, digest in data['source_hashes'].items():
        assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    check_scope(data)
    counts = verify_prefixes(data['backward_prefix_layers'])
    verify_membership_interface(data)
    boundary = verify_boundary(data)
    controls = verify_controls(data['literal_membership_controls'])
    verify_loss_witness(data['strict_rank_loss_witness'])
    return {'status': 'base122_padding_rank_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3214, 'prefix_counts': counts,
            'complete_width_seven_preimages': boundary, **controls,
            'new_producer_arithmetic_imported': False,
            'all_positive_half_block_return_cycles_excluded': True,
            'exceptional_modular_block_counts_included': True,
            'all_broad_orbits_terminate_asserted': False,
            'all_self_similarity_mechanisms_excluded_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


if __name__ == '__main__':
    path = ROOT/CERTIFICATE
    report = validate(json.loads(gzip.decompress(path.read_bytes())))
    report.update(certificate=CERTIFICATE, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    (ROOT/'results/base122_padding_rank_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))
