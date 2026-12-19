#!/usr/bin/env python3
"""Independently reconstruct the normalized Q-image language and witnesses."""
from collections import deque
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

CHECKPOINT = 'results/structure_checkpoint_verification.json'
CHECKPOINT_SHA = 'd00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203'
CERTIFICATE = 'results/quaternary_normalized_images_certificate.json.gz'
BOUND_FILES = {
    CHECKPOINT, 'docs/quaternary-normalized-images.md',
    'lychrelf/quaternary_normalized_images.py',
    'scripts/certify_quaternary_normalized_images.py',
    'scripts/validate_quaternary_normalized_images.py',
    'tests/test_quaternary_normalized_images.py',
    'lychrelf/quaternary_auxiliary_defects.py',
    'docs/quaternary-auxiliary-defects.md',
    'docs/quaternary-auxiliary-normalization.md',
    'scripts/validate_binary_guarded_returns.py',
    'scripts/validate_binary_flexible_returns.py',
}
CARRIES = tuple(product((0, 1), (0, 1), (0, 1), (0, 1), range(4)))
ROOTS = ((0, 0, 1, 0, 0), (0, 0, 1, 1, 1))


@lru_cache(None)
def local(state, symbol):
    c, d, e, f, k = state
    result = []
    for cc, dd, ee, ff in product((0, 1), repeat=4):
        u, v = symbol+c-4*cc, symbol+dd-4*d
        a, z = u+v+e-4*ee, u+v+ff-4*f
        if all(0 <= x < 4 for x in (u, v, a, z)):
            result.append((a+k, (cc, dd, ee, ff, z)))
    return tuple(result)


def terminal(state, digit):
    c, d, e, f, k = state
    if digit is None:
        return k if c == d and e == f else None
    u = 2*digit+c-4*d
    a = 2*u+e-4*f
    return a+k if 0 <= u < 4 and 0 <= a < 4 else None


@lru_cache(None)
def by_output(state, value):
    return tuple((symbol, target) for symbol in range(7)
                 for output, target in local(state, symbol) if output == value)


def backward_witness(pairs, center, padding):
    outputs = (2,)*padding+tuple(pairs)
    if center is None and not outputs:
        return None
    body = outputs if center is not None else outputs[:-1]
    possible = {}
    for q in CARRIES:
        digits = (None,) if center is not None else range(4)
        for x in digits:
            if terminal(q, x) == (center if center is not None else outputs[-1]):
                possible[q] = ((), x)
                break
    for output in reversed(body):
        previous = {}
        for q in CARRIES:
            for symbol, target in by_output(q, output):
                if target in possible:
                    tail, center_digit = possible[target]
                    previous[q] = ((symbol,)+tail, center_digit)
                    break
        possible = previous
    for q in ROOTS:
        if q in possible:
            return possible[q]
    return None


def literal_control(pairs, center, output_pairs, output_center):
    digits = [min(s, 3) for s in pairs]
    digits += [] if center is None else [center]
    digits += [max(s-3, 0) for s in reversed(pairs)]
    width = len(digits)
    value = sum(d*4**i for i, d in enumerate(digits))
    reversed_value = sum(d*4**i for i, d in enumerate(reversed(digits)))
    first = value+reversed_value
    assert first < 4**width
    first_digits = [(first//4**i) % 4 for i in range(width)]
    output = first+sum(d*4**i for i, d in enumerate(reversed(first_digits)))+1
    output_digits = [(output//4**i) % 4 for i in range(width+1)]
    sums = tuple(output_digits[i]+output_digits[-1-i] for i in range((width+1)//2))
    digit = output_digits[(width+1)//2] if (width+1) % 2 else None
    assert (sums, digit) == (tuple(output_pairs), output_center)
    return value, width, output


def verify(certificate, bounded=True, hashes=True):
    assert certificate['schema'] == 'quaternary-normalized-images-v1'
    assert certificate['base'] == 4 and certificate['map'] == 'Q'
    assert certificate['checkpoint'] == CHECKPOINT
    assert certificate['checkpoint_sha256'] == CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert certificate['preserved_non_overview_bindings'] == preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1315
    assert set(certificate['source_hashes']) == BOUND_FILES
    if hashes:
        for name, digest in certificate['source_hashes'].items():
            assert sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    for flag in ('language_is_radial_not_literal', 'all_width_exact_normalized_image_language',
                 'universal_padding_pairs_is_sharp'):
        assert certificate[flag] is True
    assert certificate['all_normalized_cycles_are_fixed_asserted'] is False
    assert certificate['ordinary_lychrel_existence_asserted'] is False
    assert certificate['universal_padding_pairs'] == 3
    assert certificate['witness_source_width'] == 'target_width+5'
    saturated = frozenset((c, d, e, f, 1-e+f) for c, d, e, f in product((0, 1), repeat=4))
    assert frozenset(map(tuple, certificate['saturated_carries'])) == saturated
    frontier, found = frozenset(ROOTS), []
    while frontier not in found:
        found.append(frontier)
        frontier = frozenset(target for q in frontier for _, target in by_output(q, 2))
    assert [len(s) for s in found] == [2, 4, 8, 16]
    assert found[-1] == saturated and all(a <= b for a, b in zip(found, found[1:]))
    assert certificate['repeat_frontier'] == found.index(frontier) == 3
    assert [frozenset(map(tuple, row)) for row in certificate['twos_frontiers']] == found
    dfa = certificate['dfa']
    states = [(frozenset(map(tuple, row['carries'])), row['even'], row['initial']) for row in dfa['states']]
    assert len(states) == dfa['state_count'] == 234 and len(set(states)) == len(states)
    assert states[0] == (saturated, True, True)
    index = {state: i for i, state in enumerate(states)}
    assert len(dfa['transitions']) == len(states)
    seen, todo = {0}, deque([0])
    while todo:
        i = todo.popleft()
        carries, even, initial = states[i]
        assert len(dfa['transitions'][i]) == 7
        assert dfa['even_acceptance'][i] == even
        odd = [d for d in range(4) if any(terminal(q, None) == d for q in carries)]
        assert dfa['odd_accepting_digits'][i] == odd
        for symbol in range(7):
            if initial and symbol == 2:
                target = (frozenset(), False, False)
            else:
                nxt = frozenset(t for q in carries for _, t in by_output(q, symbol))
                is_even = any(terminal(q, d) == symbol for q in carries for d in range(4))
                target = (nxt, is_even, False)
            j = index[target]
            assert dfa['transitions'][i][symbol] == j
            if j not in seen:
                seen.add(j)
                todo.append(j)
    assert len(seen) == len(states)
    sharp = certificate['sharpness']
    assert sharp['target_pairs'] == [0, 4, 0, 2] and sharp['target_center'] is None
    assert sharp['preimages_for_padding_zero_through_three'][:3] == [None]*3
    for padding in range(4):
        witness = backward_witness((0, 4, 0, 2), None, padding)
        assert (witness is not None) == (padding == 3)
        if witness is not None:
            literal_control(*witness, (2,)*padding+(0, 4, 0, 2), None)
    # Replay the producer's independently chosen sharp witness as well.
    value, width = sharp['preimages_for_padding_zero_through_three'][3]
    digits = [(value//4**i) % 4 for i in range(width)]
    pairs = tuple(digits[i]+digits[-1-i] for i in range(width//2))
    center = digits[width//2] if width % 2 else None
    v, n, output = literal_control(pairs, center, (2, 2, 2, 0, 4, 0, 2), None)
    assert (value, width) == (v, n)
    assert sharp['three_padding_image'] == [output, width+1]
    obstruction_edges = []
    for row in certificate['prefix_rank_obstruction']:
        ps, center = tuple(row['source_pairs']), row['source_center']
        predecessor = backward_witness(ps, center, 3)
        assert predecessor is not None
        literal_control(*predecessor, (2, 2, 2)+ps, center)
        value, width = row['canonical_source']
        digits = [(value//4**i) % 4 for i in range(width)]
        assert tuple(digits[i]+digits[-1-i] for i in range(width//2)) == ps
        assert (digits[width//2] if width % 2 else None) == center
        image_value, image_width = row['image_predecessor_with_three_pairs']
        image_digits = [(image_value//4**i) % 4 for i in range(image_width)]
        image_pairs = tuple(image_digits[i]+image_digits[-1-i] for i in range(image_width//2))
        image_center = image_digits[image_width//2] if image_width % 2 else None
        literal_control(image_pairs, image_center, (2, 2, 2)+ps, center)
        current = (value, width)
        for label in ('first_Q', 'second_Q'):
            value, width = current
            digits = [(value//4**i) % 4 for i in range(width)]
            rev = sum(d*4**i for i, d in enumerate(reversed(digits)))
            first = value+rev
            assert first < 4**width
            first_digits = [(first//4**i) % 4 for i in range(width)]
            output = first+sum(d*4**i for i, d in enumerate(reversed(first_digits)))+1
            current = (output, width+1)
            assert row[label] == list(current)
        output, width = current
        digits = [(output//4**i) % 4 for i in range(width)]
        sums = tuple(digits[i]+digits[-1-i] for i in range(width//2))
        middle = digits[width//2] if width % 2 else None
        assert sums == (2,)+tuple(row['target_pairs']) and middle == row['target_center']
        assert row['target_pairs'][0] != 2
        obstruction_edges.append((ps[:3], tuple(row['target_pairs'][:3])))
    assert obstruction_edges == [((1, 4, 1), (1, 4, 0)), ((1, 4, 0), (1, 4, 1))]
    checked = 0
    if bounded:
        assert [r['width'] for r in certificate['controls']] == list(range(11))
        for record in certificate['controls']:
            width, count, digest = record['width'], 0, sha256()
            total = 7**(width//2)*4**(width % 2)
            assert record['radial_sources'] == total
            for code in range(total):
                x, pairs = code, []
                for _ in range(width//2):
                    x, s = divmod(x, 7)
                    pairs.append(s)
                center = x if width % 2 else None
                state = 0
                for s in pairs:
                    state = dfa['transitions'][state][s]
                accepted = dfa['even_acceptance'][state] if center is None else center in dfa['odd_accepting_digits'][state]
                witness = backward_witness(pairs, center, 3)
                normalized = not pairs or pairs[0] != 2
                assert accepted == (normalized and witness is not None)
                if accepted:
                    _, source_width, _ = literal_control(*witness, (2, 2, 2)+tuple(pairs), center)
                    assert source_width == width+5
                    count += 1
                digest.update((json.dumps([code, accepted], separators=(',', ':'))+'\n').encode())
                checked += 1
            assert count == record['accepted'] and digest.hexdigest() == record['decision_sha256']
    return {'status': 'quaternary_normalized_images_independently_verified',
            'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
            'preserved_non_overview_bindings': 1315,
            'dfa_states': len(states), 'saturated_carries': len(saturated),
            'bounded_radial_sources_checked': checked, 'sharp_padding': 3}


if __name__ == '__main__':
    path = ROOT/CERTIFICATE
    with gzip.open(path, 'rt') as stream:
        result = verify(json.load(stream))
    result.update(certificate=CERTIFICATE, certificate_sha256=sha256(path.read_bytes()).hexdigest())
    destination = ROOT/'results/quaternary_normalized_images_validation.json'
    destination.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps(result, sort_keys=True))
