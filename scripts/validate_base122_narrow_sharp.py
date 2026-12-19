"""Independently exclude 25 narrow steps and replay the sharp finite witness.

Forward paths use Boolean carry columns; image frontiers use literal high
digits. No arithmetic from the new producer is imported.
"""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_base122_center_images import I, walk, closes
from scripts.validate_base122_recurrent_centers import (
    P, Q0, digits, freeze, literal_step, number, output_paths, radial,
    sink_pruning,
)
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/entry_checkpoint_verification.json'
CHECKPOINT_SHA = 'c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979'
CERTIFICATE = 'results/base122_narrow_sharp_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT,
    'docs/base122-narrow-sharp.md', 'lychrelf/base122_narrow_sharp.py',
    'scripts/certify_base122_narrow_sharp.py',
    'scripts/validate_base122_narrow_sharp.py',
    'tests/test_base122_narrow_sharp.py',
    'docs/base122-rank-zero.md', 'docs/base122-branch-runs.md',
    'docs/base122-padding-rank.md', 'docs/base122-recurrent-centers.md',
    'docs/base122-center-images.md',
    'lychrelf/base122_rank_zero.py', 'lychrelf/base122_branch_runs.py',
    'lychrelf/base122_padding_rank.py', 'lychrelf/base122_center_images.py',
    'lychrelf/base122_recurrent_centers.py',
    'lychrelf/stationary_plateau_buffers.py',
    'scripts/validate_base122_rank_zero.py',
    'scripts/validate_base122_branch_runs.py',
    'scripts/validate_base122_padding_rank.py',
    'scripts/validate_base122_center_images.py',
    'scripts/validate_base122_recurrent_centers.py',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
    'results/base122_rank_zero_certificate.json.gz',
    'results/base122_rank_zero_validation.json',
    'results/base122_branch_runs_certificate.json.gz',
    'results/base122_branch_runs_validation.json',
    'results/base122_padding_rank_certificate.json.gz',
    'results/base122_padding_rank_validation.json',
    'results/base122_recurrent_centers_certificate.json.gz',
    'results/base122_recurrent_centers_validation.json',
    'results/base122_center_images_certificate.json.gz',
    'results/base122_center_images_validation.json',
}
TARGET_RUN = 25
HEADS = ((199, 109, 129, 115), (199, 109, 129, 117))


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def read_dependency(name):
    """Bind an earlier successful reconstruction and all of its inputs."""
    certificate = f'results/{name}_certificate.json.gz'
    report = json.loads((ROOT/f'results/{name}_validation.json').read_text())
    assert report['status'] == f'{name}_independently_verified'
    assert report['certificate'] == certificate
    assert report['certificate_sha256'] == digest(ROOT/certificate)
    saved = json.loads(gzip.decompress((ROOT/certificate).read_bytes()))
    for path, expected in saved['source_hashes'].items():
        assert digest(ROOT/path) == expected, (name, path)
    return saved


def verify_ranks(graph, live):
    """Recheck the partition and independently rank the frozen narrow graph."""
    words = tuple(map(tuple, graph['words']))
    assert words == tuple(sorted(set(words)))
    assert all(1 <= len(word) <= 4 for word in words)
    assert all(type(symbol) is int and 0 <= symbol <= 242
               for word in words for symbol in word)
    expected = {prefix+(symbol,) for length in range(1, 5)
                for prefix in live[length-1] for symbol in range(243)
                if prefix+(symbol,) not in live[length]
                and walk(I, prefix+(symbol,))}
    expected.difference_update(((158,), (159,)))
    expected.update((head, symbol) for head in (158, 159) for symbol in range(243)
                    if walk(I, (head, symbol)))
    assert words == tuple(sorted(expected)) and len(words) == 738
    classes = set(words)
    assert all(not any(word[:length] in classes for length in range(1, len(word)))
               for word in words), 'the partition must be prefix-free'
    assert freeze(graph['image_frontiers']) == tuple(tuple(sorted(walk(I, word)))
                                                    for word in words)
    compatible_live = [word for word in sorted(live[4]) if walk(I, word)]
    assert compatible_live == [P], 'rank zero must exclude the only live image head'
    assert graph['refine_two_symbols'] is True
    vertices = set(range(len(words)))
    all_edges = freeze(graph['edges'])
    assert all(type(a) is int and type(b) is int and a in vertices and b in vertices
               and branch in (0, 1) for a, b, branch in all_edges)
    edges = {(a, b) for a, b, branch in all_edges if branch == 1}
    remaining, ranks = sink_pruning(vertices, edges)
    assert not remaining and set(ranks) == vertices
    saved = [row for row in graph['branch_bounds']
             if row['scope'] == 'all' and row['branch'] == 1]
    assert len(saved) == 1
    assert saved[0]['cyclic_components'] == []
    assert saved[0]['maximum'] == max(ranks.values()) == 26
    assert freeze(saved[0]['ranks']) == tuple(sorted(ranks.items()))
    result = {word: ranks[index] for index, word in enumerate(words)}
    assert tuple(sorted(word for word, rank in result.items() if rank >= TARGET_RUN)) == HEADS
    assert [result[head] for head in HEADS] == [26, 25]
    return result


def frozen_ranks():
    graph = read_dependency('base122_rank_zero')['refined_graph']
    recurrent = read_dependency('base122_recurrent_centers')
    read_dependency('base122_branch_runs')
    read_dependency('base122_padding_rank')
    read_dependency('base122_center_images')
    live = {0: {()}}
    for row in recurrent['prefix_layers'][:4]:
        live[row['depth']] = {tuple(word) for word in row['live_vertices']}
    assert set(live) == set(range(5))
    assert [len(live[length]) for length in range(5)] == [1, 1, 2, 4, 8]
    assert all({word[:-1] for word in live[length]} <= live[length-1]
               for length in range(1, 5))
    return verify_ranks(graph, live)


def class_rank(word, ranks):
    matches = [ranks[word[:length]] for length in range(1, len(word)+1)
               if word[:length] in ranks]
    assert len(matches) <= 1, 'each eligible word has a unique prefix class'
    return matches[0] if matches else -1


def verify_exclusions(saved, ranks):
    assert len(saved) == len(HEADS)
    word_count = endpoint_count = 0
    layer_sizes = []
    for record, head in zip(saved, HEADS):
        assert freeze(record['head']) == head
        assert record['initial_rank'] == ranks[head]
        layers = record['layers']
        assert 1 < len(layers) <= TARGET_RUN+1
        current = {head}
        sizes = []
        for time, layer in enumerate(layers):
            assert layer['time'] == time
            assert layer['minimum_required_rank'] == TARGET_RUN-time
            assert freeze(layer['words']) == tuple(sorted(current))
            assert all(len(word) == 4 and walk(I, word)
                       and class_rank(word, ranks) >= TARGET_RUN-time for word in current)
            frontiers = tuple(tuple(sorted(walk(I, word))) for word in sorted(current))
            assert freeze(layer['image_frontiers']) == frontiers
            endpoints = {(word, output, state) for word in current
                         for output, state in output_paths(word, Q0)[-1]}
            assert freeze(layer['endpoints']) == tuple(sorted(endpoints))
            following = set()
            for _, output, _ in endpoints:
                assert len(output) == 4
                if not walk(I, output):
                    continue
                rank = class_rank(output, ranks)
                assert rank >= 0 or output == P
                if rank >= TARGET_RUN-time-1:
                    following.add(output)
            assert freeze(layer['next_words']) == tuple(sorted(following))
            sizes.append(len(current))
            word_count += len(current)
            endpoint_count += len(endpoints)
            if not current:
                assert time == len(layers)-1 and not endpoints and not following
            else:
                assert time < len(layers)-1 and time < TARGET_RUN
            current = following
        assert not layers[-1]['words'] and not current
        layer_sizes.append(sizes)
    assert layer_sizes == [[1, 1, 2, 3, 5, 10, 20, 40, 0],
                           [1, 2, 3, 5, 10, 20, 40, 0]]
    assert (word_count, endpoint_count) == (163, 652)
    return {'starting_heads': len(HEADS), 'frontier_sizes': layer_sizes,
            'word_occurrences': word_count, 'complete_endpoint_occurrences': endpoint_count}


def verify_witness(rows):
    assert len(rows) == 71
    current = digits(467020636721267015351, 10)
    branches = []
    for time, row in enumerate(rows):
        assert row['time'] == time and row['state'] == number(current)
        assert all(type(x) is int for x in row['state'])
        assert len(current) == 10+time
        pairs = radial(current)
        middle = current[len(current)//2] if len(current) % 2 else None
        assert row['pairs'] == list(pairs) and row['middle'] == middle
        assert row['belongs_to_L'] is True
        assert any(closes(state, middle) for state in walk(I, pairs))
        assert row['rank_zero'] is True and pairs[:4] != P
        following = literal_step(current)
        narrow = literal_step(current, narrow=True)
        branch = None if following is None else int(narrow is not None)
        assert row['next_branch'] == branch
        if following is None:
            assert time == 70 and narrow is None
        else:
            assert time < 70 and number(following) == rows[time+1]['state']
            if narrow is not None:
                assert following == narrow
            branches.append(branch)
            current = following
    assert rows[0]['pairs'] == [199, 109, 129, 115, 127]
    assert branches[:24] == [1]*24 and branches[24] == 0
    assert rows[-1]['next_branch'] is None
    return {'literal_maps_replayed': 70, 'literal_states_replayed': 71,
            'sharp_initial_narrow_run': 24, 'full_broad_lifetime': 70}


def check_scope(data):
    assert data['schema'] == 'base122-narrow-sharp-v1' and data['base'] == 122
    for key, value in (('target_run', 25), ('maximum_consecutive_narrow_maps', 24),
                       ('minimum_width', 8)):
        assert type(data[key]) is int and data[key] == value
    for key in ('requires_exact_image_language_L', 'requires_rank_zero', 'bound_sharp'):
        assert data[key] is True
    for key in ('all_width_termination_asserted', 'ordinary_lychrel_existence_asserted',
                'arbitrary_quotient_paths_asserted_realizable', 'uses_solver_unsat_as_proof'):
        assert data[key] is False
    if 'all_width_rank_zero_bound' in data:
        assert data['all_width_rank_zero_bound'] == '24+max(0,8-n)'


def validate(data, bindings=True):
    if bindings:
        assert data['checkpoint'] == CHECKPOINT
        assert data['checkpoint_sha256'] == digest(ROOT/CHECKPOINT) == CHECKPOINT_SHA
        assert data['preserved_non_overview_bindings'] == 3350
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 3350
        assert set(data['source_hashes']) == BOUND_FILES
        for path, expected in data['source_hashes'].items():
            assert digest(ROOT/path) == expected, path
    check_scope(data)
    ranks = frozen_ranks()
    exclusions = verify_exclusions(data['exclusions'], ranks)
    witness = verify_witness(data['witness'])
    return {'status': 'base122_narrow_sharp_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 3350,
            'minimum_width': 8, 'maximum_consecutive_narrow_maps': 24,
            'requires_exact_image_language_L': True, 'requires_rank_zero': True,
            'bound_sharp': True, 'exclusions': exclusions, **witness,
            'new_producer_arithmetic_imported': False,
            'all_width_termination_asserted': False,
            'ordinary_lychrel_existence_asserted': False}


def main():
    path = ROOT/CERTIFICATE
    report = validate(json.loads(gzip.decompress(path.read_bytes())))
    report.update(certificate=CERTIFICATE, certificate_sha256=digest(path))
    (ROOT/'results/base122_narrow_sharp_validation.json').write_text(
        json.dumps(report, indent=2)+'\n')
    print(json.dumps(report))


if __name__ == '__main__':
    main()
