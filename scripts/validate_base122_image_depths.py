"""Independent inverse-stream, literal ancestry, and phase-tail verification."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base122_center_images import (
    I, P, PB, decode, digits, inverse_column, literal, radial,
)
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/twisted_checkpoint_verification.json'
CHECKPOINT_SHA = '83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3'
CERTIFICATE = 'results/base122_image_depths_certificate.json.gz'
PREREQUISITES = ('base122_padding_rank', 'base122_center_images', 'compatible_higher_periods')
BOUND_FILES = {CHECKPOINT, 'docs/base122-image-depths.md',
    'lychrelf/base122_image_depths.py', 'scripts/certify_base122_image_depths.py',
    'scripts/validate_base122_image_depths.py', 'tests/test_base122_image_depths.py',
    'lychrelf/base122_center_images.py', 'scripts/validate_base122_center_images.py',
    'scripts/validate_binary_guarded_returns.py', 'scripts/validate_binary_flexible_returns.py',
    'docs/base122-padding-rank.md', 'docs/base122-center-images.md',
    'docs/compatible-higher-periods.md', 'docs/base122-recurrent-centers.md',
    *(f'results/{package}{suffix}' for package in PREREQUISITES
      for suffix in ('_certificate.json.gz', '_validation.json'))}


def read(name):
    payload = (ROOT/name).read_bytes()
    return json.loads(gzip.decompress(payload) if name.endswith('.gz') else payload)


def digest(name):
    return sha256((ROOT/name).read_bytes()).hexdigest()


@lru_cache(maxsize=32768)
def columns(state, symbol):
    if state is None:
        return tuple(((0, f, 1, 1, 233-f-symbol), None) for f in (0, 1)
                     if 0 <= 233-f-symbol < 122)
    result = []
    for high in range(122):
        low = 242-symbol-high
        if not 0 <= low < 122:
            continue
        for carries, original_sum in inverse_column(state, high):
            result.append((carries+(low,), original_sum))
    return tuple(result)


@lru_cache(maxsize=32768)
def advance(states, symbol):
    partial = {((), symbol)}
    for state in states:
        following = set()
        for prefix, emitted in partial:
            if emitted is None:
                following.add((prefix+(state,), None))
            else:
                following.update((prefix+(q,), source) for q, source in columns(state, emitted))
        partial = following
    return frozenset(partial)


def consume(states, pairs):
    for symbol in pairs:
        states = frozenset(after for before in states for after, _ in advance(before, symbol))
    return states


@lru_cache(maxsize=32768)
def endings(state, middle):
    if state is None:
        return (((), None),) if middle == 112 else ()
    if middle is not None:
        return tuple(((source,), None) for (a, b, c, d), source
                     in inverse_column(state, 121-middle) if a == b and c == d)
    alpha, beta, a, c, pending = state
    return tuple(((), x) for x in range(122)
                 if 0 <= 2*x+a-122*c < 122 and
                 2*(2*x+a-122*c)+alpha-122*beta == pending)


@lru_cache(maxsize=32768)
def closes(states, middle):
    pending = {(states, middle)}
    while pending:
        current, central = pending.pop()
        if not current:
            return True
        for pairs, next_middle in endings(current[0], central):
            tails = consume(frozenset((current[1:],)), pairs)
            pending.update((tail, next_middle) for tail in tails)
    return False


def twist(pairs, middle, blocks):
    prefix = (P+PB)*(blocks//2)+(P if blocks % 2 else ())
    return (prefix+tuple(242-s for s in pairs) if blocks % 2 else prefix+tuple(pairs),
            None if middle is None else 121-middle if blocks % 2 else middle)


def verify_controls(rows):
    assert [(r['depth'], r['width']) for r in rows] == list(product(range(1, 5), range(4)))
    cases = witnesses = 0
    expected = [[1, 1, 122, 122], [0, 1, 1, 113], [0, 0, 1, 1], [0, 0, 0, 1]]
    for row in rows:
        depth, width = row['depth'], row['width']
        assert row['radial_candidates'] == 243**(width//2)*122**(width % 2)
        assert row['half_blocks_checked'] == [1, 2, 3]
        accepted = set()
        for pairs in product(range(243), repeat=width//2):
            reduced = consume(frozenset((None,)*(depth-1)+(q,) for q in I), pairs)
            fronts = {k: consume(frozenset(((None,)*depth,)), twist(pairs, None, k)[0])
                      for k in (1, 2, 3)}
            for middle in (range(122) if width % 2 else (None,)):
                answer = any(closes(q, middle) for q in reduced)
                if answer:
                    accepted.add((pairs, middle))
                for k, frontier in fronts.items():
                    central = twist((), middle, k)[1]
                    assert any(closes(q, central) for q in frontier) == answer
                    cases += 1
        saved = {(tuple(w['pairs']), w['middle']) for w in row['witnesses']}
        assert len(saved) == len(row['witnesses']) and saved == accepted
        assert row['accepted'] == len(accepted) == expected[depth-1][width]
        for witness in row['witnesses']:
            value, n = witness['source']
            assert n == width+8-depth and 0 <= value < 122**n
            word = [value//122**i % 122 for i in range(n)]
            for _ in range(depth):
                word = literal(word)
                assert word is not None
            assert radial(word) == twist(witness['pairs'], witness['middle'], 1)
            witnesses += 1
    assert cases == 360144 and witnesses == 364
    return cases, witnesses


def verify_ordinary(rows):
    assert [(r['depth'], r['output_width']) for r in rows] == list(product(range(1, 5), range(5)))
    targets = 0
    for row in rows:
        width, depth = row['output_width'], row['depth']
        source_width = width-depth
        sources = 0 if source_width < 0 else 243**(source_width//2)*122**(source_width % 2)
        assert row['source_radial_candidates'] == sources
        images = set()
        for code in range(sources):
            word = digits(*decode(code, source_width))
            for _ in range(depth):
                word = literal(word)
                if word is None:
                    break
            if word is not None:
                images.add(radial(word))
        assert [(tuple(p), m) for p, m in row['image_radials']] == sorted(images, key=str)
        for pairs in product(range(243), repeat=width//2):
            front = consume(frozenset(((None,)*depth,)), pairs)
            for middle in (range(122) if width % 2 else (None,)):
                assert any(closes(q, middle) for q in front) == ((pairs, middle) in images)
                targets += 1
    assert targets == 356244
    return targets


def verify_prerequisites():
    loaded = {}
    for package in PREREQUISITES:
        certificate = 'results/'+package+'_certificate.json.gz'
        report = read('results/'+package+'_validation.json')
        assert report['status'] == package+'_independently_verified'
        assert report['certificate'] == certificate and report['certificate_sha256'] == digest(certificate)
        loaded[package] = read(certificate)
        for name, expected in loaded[package]['source_hashes'].items():
            assert digest(name) == expected, name
    rank = loaded['base122_padding_rank']
    for field in ('all_actual_broad_outputs_belong_to_L', 'L_membership_unchanged_by_positive_padding',
                  'backward_padding_rigidity_on_L', 'padding_rank_nonincreasing_on_L'):
        assert rank[field] is True
    higher = loaded['compatible_higher_periods']
    assert higher['noncritical_period_four_necessary_rays_are_four_rotations']
    assert higher['period_four_limit_forces_raw_core_or_new_center_persistence']
    assert higher['analysis']['four_map_forcing_radius'] == 67
    assert higher['analysis']['exact_noncritical_center_forcing_radius'] == 231
    ray = next(r for r in higher['analysis']['necessary_rays'] if r['component_size'] == 8)
    assert all(len(word) == 44 for word in ray['prefix_phase_words'])
    tails = ray['cycle_phase_words']
    assert [tuple(242-s if phase % 2 else s for s in tail)
            for phase, tail in enumerate(tails)] == [P+PB]*4
    assert len(higher['analysis']['noncritical_ray_prefixes']) == 4
    return {'head_pair_count': 44, 'phase_tails': tails,
            'phase_complemented_tails': [list(P+PB)]*4,
            'frozen_full_period_four_graph_rebuilt_here': False}


def check_scope(data):
    assert data['schema'] == 'base122-image-depths-v1' and data['base'] == 122
    assert data['all_positive_depths_and_half_blocks'] is True
    assert data['exact_reduced_language'] == 'Image(Fhat^(d-1), L)'
    assert data['maximum_image_depth_for_width_n'] == 'n+1'
    assert data['maximum_positive_time_padding_rank_from_width_m'] == 'floor((m+1)/8)'
    assert data['noncritical_coordinatewise_period_four_limits_excluded'] is True
    for field in ('all_coordinatewise_period_four_limits_excluded',
                  'all_width_termination_asserted', 'ordinary_lychrel_existence_asserted'):
        assert data[field] is False


def verify(data, bindings=True):
    check_scope(data)
    if bindings:
        assert data['checkpoint'] == CHECKPOINT and data['checkpoint_sha256'] == CHECKPOINT_SHA
        assert digest(CHECKPOINT) == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == preserve(read(CHECKPOINT)) == 3214
        assert set(data['source_hashes']) == BOUND_FILES
        for name, expected in data['source_hashes'].items():
            assert digest(name) == expected, name
        assert data['period_four_tail_check'] == verify_prerequisites()
    cases, witnesses = verify_controls(data['controls'])
    ordinary = verify_ordinary(data['ordinary_controls'])
    word, states = [], [[0, 0]]
    while (word := literal(word)) is not None:
        states.append([sum(d*122**i for i, d in enumerate(word)), len(word)])
        assert len(states) <= 10
    assert data['empty_center_orbit'] == states and len(states) == 5
    return {'status': 'base122_image_depths_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3214,
            'complete_padded_residual_cases': cases, 'finite_ancestry_witnesses_replayed': witnesses,
            'ordinary_image_targets_checked': ordinary, 'new_producer_arithmetic_imported': False,
            'all_depth_reduction_uses_certified_backward_law': True,
            'noncritical_coordinatewise_period_four_limits_excluded': True,
            'all_width_termination_asserted': False, 'ordinary_lychrel_existence_asserted': False}


if __name__ == '__main__':
    report = verify(read(CERTIFICATE))
    report.update(certificate=CERTIFICATE, certificate_sha256=digest(CERTIFICATE))
    (ROOT/'results/base122_image_depths_validation.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))
