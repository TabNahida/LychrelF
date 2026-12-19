"""Radial tests for two equally growing periodic blocks.

A cut here is a tuple of (alpha, beta) pairs, one per time step.
The unconsumed word U satisfies

    U + reverse(U) + alpha * b**len(U) + beta = b**down * next_U.

Digits are most significant first. At the outer root alpha=beta=0.
See docs/paired-periods.md. No Lychrel verdict follows from exterior
acceptance alone.
"""

from collections import defaultdict, deque
from functools import cache, lru_cache
from itertools import product


def schedules(base, period, growth):
    """Closed endpoint walks with the least word among rotations ending in 1."""
    if not base >= 3 or not 1 <= growth <= period:
        raise ValueError("invalid endpoint parameters")
    words = set()

    @cache
    def pending(start, pair, left, over):
        if over < 0 or over > left:
            return ()
        if not left:
            return ("",) if pair == start else ()
        suffixes = []
        for incoming in (0, 1):
            bit, high = divmod(pair+incoming, base)
            if left == 1 and not bit:
                continue
            new = (1 if bit else high) + pair % base
            for tail in pending(start, new, left-1, over-bit):
                suffixes.append(str(bit)+tail)
            if bit:
                break
        return tuple(suffixes)

    for q in range(1, base+1):
        for bits in pending(q, q, period, growth):
            words.add(min(bits[j:]+bits[:j] for j, c in enumerate(bits, 1) if c == "1"))
    return sorted(words)


def modes(bits, odd=None):
    """O, H and L mean no shift, new high digit, lost low digit."""
    if not bits or set(bits) - set("01") or "1" not in bits:
        raise ValueError("a nonempty binary schedule with an overflow is required")
    if odd is None:
        return bits.translate(str.maketrans("01", "OH"))
    if odd not in (0, 1) or bits.count("1") % 2:
        raise ValueError("the center parity must close")
    out = []
    for c in bits:
        if c == "1":
            out.append("L" if odd else "H")
            odd ^= 1
        else:
            out.append("O")
    return "".join(out)


def neutral(base, pattern, carries):
    """Steady cut of reflected digits summing to b-1."""
    if len(pattern) != len(carries) or set(carries) - set("01"):
        raise ValueError("one carry bit per phase")
    return tuple((base*c-1 if t == "H" else c-1,
                  base*c+1-base if t == "L" else c)
                 for t, c in zip(pattern, map(int, carries)))


def carry_word(base, pattern, state):
    out = "".join(str(int(y > 0)) for x, y in state)
    return out if neutral(base, pattern, out) == state else None


@cache
def local(base, mode, state, first=False):
    """All pair transitions at one time, by matching integer coefficients."""
    a, d = state
    out = defaultdict(list)
    for q in range(2*base-1):
        for high in range(int(first), base):
            A = q + base*a - (base if mode == "H" else 1)*high
            if not -1 <= A < (base if mode == "H" else 1):
                continue
            for low in range(base):
                D, rem = divmod(q+d - (base if mode == "L" else 1)*low, base)
                if not rem and (1-base if mode == "L" else 0) <= D <= 1:
                    out[q].append((high+low, (A, D), high, low))
    return dict(out)


@lru_cache(maxsize=50000)
def segment(base, pattern, state, first=False):
    """Map initial sums to (final sum, inner cut) for a short temporal segment."""
    rows = local(base, pattern[0], state[0], first)
    if len(pattern) == 1:
        return {q: tuple((r, (s,)) for r, s, _, _ in edges) for q, edges in rows.items()}
    suffix = segment(base, pattern[1:], state[1:], first)
    result = {}
    for q, edges in rows.items():
        choices = tuple((end, (s,)+rest) for r, s, _, _ in edges
                        for end, rest in suffix.get(r, ()))
        if choices:
            result[q] = choices
    return result


def exterior_steps(base, pattern, state):
    """All successors with no lookahead or temporal quotient."""
    first = not state
    if first:
        state = ((0, 0),)*len(pattern)
    size = (len(pattern)+3)//4
    groups = [segment(base, pattern[i:i+size], state[i:i+size], first)
              for i in range(0, len(pattern), size)]
    if not all(groups):
        return

    def follow(i, q, parts):
        if i == len(groups):
            if q == q0:
                yield parts
            return
        for r, tail in groups[i].get(q, ()):
            yield from follow(i+1, r, parts+tail)
    for q0 in groups[0]:
        yield from follow(0, q0, ())


def rotations(pattern):
    return [j for j in range(len(pattern)) if pattern[j:]+pattern[:j] == pattern]


def exterior(base, bits, *, quotient=True, limit=None):
    """Exhaust a full graph and test for closed walks of length growth/2."""
    pattern = modes(bits)
    length = bits.count("1")//2
    if 2*length != bits.count("1"):
        raise ValueError("growth must be even")
    turns = rotations(pattern) if quotient else [0]

    def orbit(state):
        return {state[j:]+state[:j] for j in turns}

    index = {(): 0}
    states = [()]
    depth = [0]
    graph = []
    incoming = [0]
    vertices = edges = 0
    for i, state in enumerate(states):
        links = []
        for v in exterior_steps(base, pattern, state):
            if len(turns) > 1:
                v = min(orbit(v))
            j = index.get(v)
            if j is None:
                j = len(states)
                if limit is not None and j >= limit:
                    raise RuntimeError("exterior limit, no conclusion")
                index[v] = j
                states.append(v)
                incoming.append(0)
                depth.append(depth[i]+1)
            links.append(j)
            incoming[j] += 1
        graph.append(links)
        copies = len(orbit(state)) if len(turns) > 1 else 1
        vertices += copies
        edges += copies*len(links)
    # Deleting vertices with no incoming edge preserves all closed walks.
    queue = deque(i for i, n in enumerate(incoming) if not n)
    while queue:
        for j in graph[queue.popleft()]:
            incoming[j] -= 1
            if not incoming[j]:
                queue.append(j)
    hits = set()

    def check(start, state, left, changed):
        if not left:
            if state == start:
                c = carry_word(base, pattern, start)
                if changed or not c:
                    raise ValueError(f"general periodic interface at {base}, {bits}")
                if sum(v == start for v in exterior_steps(base, pattern, start)) != 1:
                    raise ValueError("multiple labels on a loop")
                for t in orbit(start):
                    hits.add((carry_word(base, pattern, t), depth[index[start]]))
            return
        for v in exterior_steps(base, pattern, state):
            check(start, v, left-1, changed or v != start)

    for i, n in enumerate(incoming):
        if not n:
            continue
        current = {i}
        for _ in range(length-1):
            current = {j for v in current for j in graph[v]}
        if any(i in graph[j] for j in current):
            # A return modulo rotation may be spurious. Check actual walks.
            check(states[i], states[i], length, False)
    return vertices, edges, sorted(hits)


def cap(base, pattern, state):
    """Exact arithmetic at the innermost zero- or one-digit gap."""
    start = pattern.index("H")
    value = 0
    odd = False
    for j in range(start, start+len(pattern)):
        i = j % len(pattern)
        a, d = state[i]
        bit = pattern[i]
        value = 2*value + a*(base if odd else 1) + d
        if bit != "O":
            odd = not odd
        if not 0 <= value < (base if odd else 1):
            return False
    return True


def center_groups(pattern, root):
    """Split just before every L. Each group contains one H."""
    starts = [j for j, m in enumerate(pattern) if m == "L"]
    length = len(pattern)
    for i, j in zip(starts, starts[1:]+[length+starts[0]]):
        yield (pattern*2)[i:j], (root*2)[i:j]


@cache
def group_info(base, pattern, state):
    """Compute possible pair sums for a temporal segment starting at L.

    The next L requires a unique incoming sum. Also compute what an
    immediate cap would require at both ends of this segment.
    """
    options = segment(base, pattern, state)
    a, d = state[0]
    source = base-1 if d in (1, 1-base) else -base*a-d
    if options and set(options) != {source}:
        raise ArithmeticError("the L equation did not determine the input")
    by_sum = defaultdict(list)
    for q, target in options.get(source, ()):
        by_sum[q].append(target)
    digit = 0
    odd = False
    terminal = source % 2 == 0 and source == -base*a-d
    for bit, (a, d) in zip(pattern[1:], state[1:]):
        digit = 2*digit + (base if odd else 1)*a + d
        if bit == "H":
            odd = True
        terminal &= 0 <= digit < (base if odd else 1)
    end = 2*digit if terminal else -1
    return source, end, dict(by_sum)


@cache
def group_choices(base, pattern, state, target_sum):
    """Try each successor and retain a one-layer feasibility mask."""
    moves = group_info(base, pattern, state)[2]
    result = []
    for t in moves.get(target_sum, ()):
        source, end, out = group_info(base, pattern, t)
        allowed = sum(1 << q for q in out)
        if end >= 0:
            allowed |= 1 << end
        result.append((t, source, allowed))
    return result


def center_scan(base, bits, carries, odd, *, exhaust=False, limit=None, witness=None):
    """Shortest centered cap, or a complete rejection at all radii.

    By default stop after checking every vertex of the first successful
    radius. In exhaustive mode store the reverse graph and all caps too.
    """
    pattern = modes(bits, odd)
    state = neutral(base, pattern, carries)
    parts, root = zip(*center_groups(pattern, state))
    seen = {root: 0}
    current = [root]
    graph = defaultdict(list)
    terminals = []
    parents = [-1]
    edges = 0
    sizes = []
    counts = {}
    while current:
        radius = len(sizes)
        sizes.append(len(current))
        following = []
        for state in current:
            rows = [group_info(base, p, s) for p, s in zip(parts, state)]
            dest = [r[0] for r in rows[1:]+rows[:1]]
            if all(r[1] == q for r, q in zip(rows, dest)):
                terminals.append(seen[state])
                counts[radius] = counts.get(radius, 0)+1
            if terminals and not exhaust:
                continue
            if any(q not in row[2] for row, q in zip(rows, dest)):
                continue
            opts = [group_choices(base, p, s, q) for p, s, q in zip(parts, state, dest)]
            for chosen in product(*opts):
                if any(not (prev[2] >> u[1] & 1) for prev, u in zip(chosen[-1:]+chosen, chosen)):
                    continue
                nxt = tuple(u[0] for u in chosen)
                if nxt not in seen:
                    if limit is not None and len(seen) >= limit:
                        raise RuntimeError("center limit, no conclusion")
                    seen[nxt] = len(seen)
                    if witness is not None:
                        parents.append(seen[state])
                    following.append(nxt)
                edges += 1
                if exhaust:
                    graph[seen[nxt]].append(seen[state])
        if terminals and not exhaust:
            break
        current = following
    report = {"levels": sizes, "caps": counts}
    if not terminals or exhaust:
        report.update(vertices=len(seen), edges=edges)
    if exhaust:
        live = set(terminals)
        work = list(live)
        for v in work:
            for u in graph[v]:
                if u not in live:
                    live.add(u)
                    work.append(u)
        report.update(useful_vertices=len(live), useful_edges=sum(len(graph[v]) for v in live))
    if witness is not None and terminals:
        path = set()
        j = terminals[0]
        while j >= 0:
            path.add(j)
            j = parents[j]
        shift = pattern.index("L")
        for chunks, idx in seen.items():
            if idx in path:
                word = sum(chunks, ())
                witness.append(word[-shift:] + word[:-shift] if shift else word)
    return report


def outer_path(base, bits, carries):
    """A shortest path from canonical ends, for a known reachable target."""
    pattern = modes(bits)
    target = neutral(base, pattern, carries)
    parents = {(): None}
    queue = [()]
    for u in queue:
        if u == target:
            path = []
            while u is not None:
                path.append(u)
                u = parents[u]
            return path[::-1]
        for v in exterior_steps(base, pattern, u):
            if v not in parents:
                parents[v] = u
                queue.append(v)
    raise ValueError("unreachable neutral cut")


def labels(base, pattern, before, after):
    """Recover the high and low digits in input phase order."""
    first = not before
    if first:
        before = ((0, 0),)*len(pattern)
    rules = []
    for mode, old, new in zip(pattern, before, after):
        rules.append({q: [(r, x, y) for r, s, x, y in choices if s == new]
                      for q, choices in local(base, mode, old, first).items()})

    def walk(i, q, pairs):
        if i == len(pattern):
            return pairs[-1:]+pairs[:-1] if q == start else None
        for r, x, y in rules[i].get(q, ()):
            result = walk(i+1, r, pairs+[(x, y)])
            if result is not None:
                return result

    for start in range(2*base-1):
        out = walk(0, start, [])
        if out:
            return out
    raise ValueError("cuts are not adjacent")


def example(base, bits, carries, odd, path, *, outer=None):
    """Recover all literal endpoints and one centered word per phase."""
    if outer is None:
        outer = outer_path(base, bits, carries)
    if outer[0] or outer[-1] != neutral(base, modes(bits), carries):
        raise ValueError("bad exterior path")
    pat = modes(bits, odd)
    if path[0] != neutral(base, pat, carries) or not cap(base, pat, path[-1]):
        raise ValueError("bad center path")
    shells = [labels(base, modes(bits), x, y) for x, y in zip(outer, outer[1:])]
    middle = [labels(base, pat, x, y) for x, y in zip(path, path[1:])]
    mids = [[] for _ in bits]
    j = pat.index("H")
    digit = 0
    parity = False
    for _ in bits:
        a, d = path[-1][j]
        digit = 2*digit + (base if parity else 1)*a + d
        if pat[j] != "O":
            parity = not parity
        j = (j+1) % len(bits)
        if parity:
            mids[j] = [digit]
    rows = []
    for i in range(len(bits)):
        x = [link[i][0] for link in shells]
        y = [link[i][1] for link in reversed(shells)]
        core = [link[i][0] for link in middle] + mids[i] + [link[i][1] for link in reversed(middle)]
        u = (base-1)*int(carries[i-1])
        pad = pat[:i].count("L")
        rows.append((x, [u]*pad + core + [base-1-u]*pad, y, u))
    return rows


def materialize(base, row, k):
    x, core, y, u = row
    return x + [u]*k + core + [base-1-u]*k + y
