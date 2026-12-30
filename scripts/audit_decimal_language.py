"""Independent decimal visit-mask search. Python stores whole rows as byte strings."""

from collections import defaultdict
from functools import lru_cache

STATES = [(d, a, c, mismatch) for d in (1, 10) for a in range(-1, d)
          for c in range(2) for mismatch in (False, True)]
ENCODE = {s: i for i, s in enumerate(STATES)}
ROOT = len(STATES)


def transitions():
    moves = defaultdict(list)
    for i in range(ROOT+1):
        before = [(1, 0, 0, False), (10, 0, 0, False)] if i == ROOT else [STATES[i]]
        for d, a, c, bad in before:
            # Work out the input sum from the *output* digits and next carry.
            for high in range(int(i == ROOT), 10):
                for low in range(10):
                    for carry in (0, 1):
                        q = low+10*carry-c
                        if not int(i == ROOT) <= q <= 18:
                            continue
                        offset = q+10*a-d*high
                        if -1 <= offset < d:
                            label = ENCODE[d, offset, carry, bad or high != low]
                            moves[i, q].append((high+low, bytes([label]), bad or high != low))
    return dict(moves)


MOVES = transitions()


@lru_cache(maxsize=100000)
def moves(mask, state, start):
    partial = [(s, b"") for s in range(19)] if start is None else [(start, b"")]
    for bit, i in zip(mask, state, strict=True):
        partial = [(t, prefix+label) for q, prefix in partial
                   for t, label, bad in MOVES.get((i, q), ()) if bit == "0" or not bad]
        if not partial:
            break
    return partial


def column(mask, state):
    first = moves(mask[:4], state[:4], None)
    if not first:
        return ()
    paths = first
    for j in range(4, len(mask), 4):
        group, before = mask[j:j+4], state[j:j+4]
        paths = [(s, a+b) for q, a in paths for s, b in moves(group, before, q)]
        if not paths:
            return ()
    return (b for _, b in paths)


def centre(mask, state, starts):
    for v in starts:
        for bit, i in zip(mask, state, strict=True):
            d, a, c, bad = STATES[i]
            width = len(v)
            y = (int(v)+int(v[::-1]) if v else 0) + c + a * 10**width
            width += d == 10
            if not 0 <= y < 10**width:
                break
            v = str(y).zfill(width) if width else ""
            if (not bad and v == v[::-1]) != (bit == "1"):
                break
        else:
            yield v


@lru_cache(maxsize=100000)
def early(mask, state):
    return tuple(centre(mask, state, ["", *"0123456789"]))


def terminal(mask, state):
    starts = early(mask[:3], state[:3])
    return starts and next(centre(mask[3:], state[3:], starts), None) is not None


def single(mask):
    for x in range(1, 10):
        for bit in mask:
            x += int(str(x)[::-1])
            s = str(x)
            if (s == s[::-1]) != (bit == "1"):
                break
        else:
            return True
    return False


def tests(mask):
    for j in range(7, len(mask)+1):
        if len(mask) > 7 and mask[j-7:j].count("1") >= 3:
            k = min(9, j, len(mask)-1)
            if mask[j-k:j].count("1") < 4:
                k = 7
            yield j-k, j, live(mask[j-k:j])


def search(mask, collect=False, filtered=True):
    if not collect and single(mask):
        return True, 0
    allowed = list(tests(mask)) if filtered else []
    end = set()
    pred = defaultdict(list)
    root = bytes([ROOT])*len(mask)
    seen = {root}
    todo = [root]
    while todo:
        src = todo.pop()
        if src != root and terminal(mask, src):
            if not collect:
                return True, len(seen)-1
            end.add(src)
        for dst in column(mask, src):
            if any(dst[i:j] not in good for i, j, good in allowed):
                continue
            if collect and src != root:
                pred[dst].append(src)
            if dst not in seen:
                seen.add(dst)
                todo.append(dst)
    if not collect:
        return False, len(seen)-1
    todo = list(end)
    while todo:
        for v in pred.get(todo.pop(), ()):
            if v not in end:
                end.add(v)
                todo.append(v)
    return end


@lru_cache(maxsize=256)
def live(mask):
    return search(mask, collect=True)
