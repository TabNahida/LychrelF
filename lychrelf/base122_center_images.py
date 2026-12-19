"""Exact residual image language for the complemented base-122 center map.

Radial states retain the middle digit. Image membership supplies a finite
preimage, not a persistent orbit. See docs/base122-center-images.md.
"""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import struct

BASE = 122
HALF = (199, 109, 129, 116)
OTHER = tuple(242-s for s in HALF)
BLOCK = HALF+OTHER
BITS = tuple(product((0, 1), repeat=4))


def frontier(offset=9):
    return frozenset((a, b, c, d, offset+a-b) for a, b, c, d in BITS)


def complement_state(q):
    return tuple(1-v for v in q[:4])+(121-q[4],)


@lru_cache(None)
def inverse_edges(q, symbol):
    """Backsolve both additions; each edge records the source opposite sum."""
    if not 0 <= symbol <= 242:
        raise ValueError('invalid radial symbol')
    s = 242-symbol  # Undo the output digit complement.
    if q is None:
        return tuple(((0, f, 1, 1, s-9-f), None) for f in (0, 1)
                     if 0 <= s-9-f < BASE)
    alpha, beta, a, c, pending = q
    result = []
    for A, B, D, E in BITS:
        high = pending-alpha-BASE*beta+BASE*A+B
        low = s-high
        hsum = pending-alpha+BASE*A
        delta = E+BASE*D-a-BASE*c
        if not (0 <= high < BASE and 0 <= low < BASE) or (hsum-delta) % 2:
            continue
        hl, hh = (hsum-delta)//2, (hsum+delta)//2
        source = hl-a+BASE*D
        if 0 <= hl < BASE and 0 <= hh < BASE and 0 <= source <= 242:
            result.append(((A, B, D, E, low), source))
    return tuple(sorted(result))


@lru_cache(None)
def transitions(q, symbol):
    return frozenset(target for target, _ in inverse_edges(q, symbol))


def walk(states, pairs):
    for symbol in pairs:
        states = frozenset(target for q in states for target in transitions(q, symbol))
    return states


def completions(q, middle):
    """Return missing source pairs/central digits, with both carry rows closed."""
    if q is None:
        return (((), None),) if middle == 112 else ()
    alpha, beta, a, c, pending = q
    if middle is None:
        twice_h = pending-alpha+BASE*beta
        if twice_h % 2 or not 0 <= twice_h//2 < BASE:
            return ()
        twice_source = twice_h//2-a+BASE*c
        if twice_source % 2 or not 0 <= twice_source <= 242:
            return ()
        return (((), twice_source//2),)
    high = 121-middle
    answers = []
    for A, B, D, E in BITS:
        if A != B or D != E:
            continue
        if high != pending-alpha-BASE*beta+BASE*A+B:
            continue
        hsum = pending-alpha+BASE*A
        delta = E+BASE*D-a-BASE*c
        if (hsum-delta) % 2:
            continue
        hl, hh = (hsum-delta)//2, (hsum+delta)//2
        source = hl-a+BASE*D
        if 0 <= hl < BASE and 0 <= hh < BASE and 0 <= source <= 242:
            answers.append(((source,), None))
    return tuple(answers)


def accepts(pairs, middle=None, residual=True):
    pairs = tuple(pairs)
    if any(type(s) is not int or not 0 <= s <= 242 for s in pairs):
        raise ValueError('invalid radial pairs')
    if middle is not None and (type(middle) is not int or not 0 <= middle < BASE):
        raise ValueError('invalid middle digit')
    states = walk(frontier() if residual else frozenset((None,)), pairs)
    return any(completions(q, middle) for q in states)


def realize(pairs, middle=None):
    digits = [min(s, 121) for s in pairs]
    digits += [] if middle is None else [middle]
    digits += [max(s-121, 0) for s in reversed(pairs)]
    return sum(d*BASE**i for i, d in enumerate(digits)), len(digits)


def radial(value, width):
    digits = []
    for _ in range(width):
        value, d = divmod(value, BASE)
        digits.append(d)
    assert value == 0
    return tuple(digits[i]+digits[-1-i] for i in range(width//2)), \
        digits[width//2] if width % 2 else None


def reverse(value, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        result = BASE*result+digit
    assert value == 0
    return result


def step(value, width):
    power = BASE**width
    h = value+reverse(value, width)+1-power
    if not 0 <= h < power:
        return None
    return 113*power-1-h-reverse(h, width), width+1


def twisted(pairs, middle, blocks=1):
    if type(blocks) is not int or blocks < 1:
        raise ValueError('positive half-block count required')
    prefix = sum((HALF if i % 2 == 0 else OTHER for i in range(blocks)), ())
    if blocks % 2:
        pairs = tuple(242-s for s in pairs)
        middle = None if middle is None else 121-middle
    return prefix+tuple(pairs), middle


def preimage(pairs, middle=None, half_blocks=1):
    """Produce an actual source for M^k(C), or None if none exists."""
    accepts(pairs, middle)  # Validate the requested radial state.
    target_pairs, target_middle = twisted(tuple(pairs), middle, half_blocks)
    paths = {None: ()}
    for symbol in target_pairs:
        following = {}
        for q, path in paths.items():
            for target, source in inverse_edges(q, symbol):
                following.setdefault(target, path+(() if source is None else (source,)))
        paths = following
    for q, path in paths.items():
        for last, central in completions(q, target_middle):
            return realize(path+last, central)
    return None


def decode(code, width):
    pairs = []
    for _ in range(width//2):
        code, symbol = divmod(code, 243)
        pairs.append(symbol)
    return tuple(pairs), code if width % 2 else None


def deterministic_graph(edge_function=transitions):
    """Complete subset construction, with canonical BFS and symbol order."""
    start = frontier()
    states, indices, rows = [start], {start: 0}, []
    for state in states:
        row = []
        for symbol in range(243):
            following = frozenset(r for q in state for r in edge_function(q, symbol))
            if following not in indices:
                indices[following] = len(states)
                states.append(following)
            row.append(indices[following])
        rows.append(tuple(row))
    return states, rows


def graph_summary(states, rows, closure=completions):
    """Canonical graph digest is a derived byte digest, not a file binding."""
    even = [any(closure(q, None) for q in state) for state in states]
    odd = [sum(1 << m for m in range(BASE) if any(closure(q, m) for q in state))
           for state in states]
    digest = sha256(struct.pack('<I', len(states)))
    for state, row, e, o in zip(states, rows, even, odd):
        codes = sorted(q[4]*16+8*q[0]+4*q[1]+2*q[2]+q[3] for q in state)
        digest.update(struct.pack('<H', len(codes)))
        digest.update(struct.pack('<'+'H'*len(codes), *codes))
        digest.update(struct.pack('<'+'I'*243, *row))
        digest.update(bytes((int(e),))+o.to_bytes(16, 'little'))
    counts, levels = {0: 1}, []
    for pairs in range(5):
        levels.extend(({'width': 2*pairs,
                        'accepted': sum(n*even[i] for i, n in counts.items())},
                       {'width': 2*pairs+1,
                        'accepted': sum(n*odd[i].bit_count() for i, n in counts.items())}))
        if pairs < 4:
            following = Counter()
            for i, count in counts.items():
                for target in rows[i]:
                    following[target] += count
            counts = following
    return {'states': len(states), 'transitions': len(states)*243,
            'nfa_states': len(set().union(*states)), 'canonical_sha256_digest': digest.hexdigest(),
            'complete': True, 'counts': levels}


def controls(maximum_width=3):
    records = []
    for width in range(maximum_width+1):
        accepted, witnesses = 0, []
        for code in range(243**(width//2)*122**(width % 2)):
            pairs, mid = decode(code, width)
            answer = accepts(pairs, mid)
            witness = preimage(pairs, mid)
            assert answer == (witness is not None)
            if witness is not None:
                assert witness[1] == width+7
                assert radial(*step(*witness)) == twisted(pairs, mid)
                accepted += 1
                witnesses.append({'code': code, 'preimage': witness})
        records.append({'width': width, 'sources': 243**(width//2)*122**(width % 2),
                        'accepted': accepted, 'witnesses': witnesses})
    return records


def build_certificate():
    starts = (frozenset((None,)), frontier(), frontier(112))
    paths = []
    for start, word in ((starts[0], HALF), (starts[0], BLOCK),
                        (starts[1], HALF), (starts[2], OTHER)):
        layers = [start]
        for symbol in word:
            layers.append(walk(layers[-1], (symbol,)))
        paths.append({'start': sorted(start, key=str), 'word': word,
                      'layers': [sorted(layer, key=str) for layer in layers]})
    states, rows = deterministic_graph()
    return {'schema': 'base122-center-images-v1', 'base': BASE,
            'half_block': HALF, 'full_block': BLOCK, 'frontier_paths': paths,
            'residual_frontier': sorted(frontier()),
            'odd_half_frontier': sorted(frontier(112)),
            'dfa': graph_summary(states, rows), 'controls': controls(),
            'twisted_return_multiplier_mod121': 46,
            'twisted_return_multiplier_order_mod121': 110,
            'odd_width_return_target_mod123': 112,
            'all_positive_half_blocks_have_same_exact_residual_image_language': True,
            'every_accepted_center_has_preimage_for_one_half_block': True,
            'one_half_block_source_width_overhead': 7,
            'cycle_vertices_must_belong_to_residual_language': True,
            'every_accepted_center_persists_asserted': False,
            'ordinary_lychrel_existence_asserted': False}
