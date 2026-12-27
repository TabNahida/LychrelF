"""Exact radix-shift languages with quadratic and cubic families of bases."""

from __future__ import annotations

import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import proof_replay, radix_certificate, shift_visits  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

CUBIC = "m+3"
REPORT = ROOT / "results/shift_languages.json"
LEAN = ROOT / "results/shift_languages_lean.json"
MODULES = (*radix_certificate.MODULES[:radix_certificate.MODULES.index("ShiftClock")+1],
           "CarryInterior", "PacketFactor", "PacketRange", "PacketLift", "PacketCubic",
           "PacketDelay", "ShiftLanguages")
KEYS = ["Shift.Pre." + name for name in (
    "divergence", "noSplit", "cold", "hot", "constantLow", "constantHigh",
    "retreat", "decouple", "regular",
)]
KEYS += ["Packets."+name for name in (
    "factor", "mirror", "spare", "belowMax", "step", "replace", "track",
    "same", "transport", "Cubic.ready", "Cubic.link", "Cubic.openStep", "Cubic.enter",
    "Cubic.double", "Cubic.close", "Cubic.wind", "Cubic.result", "Cubic.parameters",
    "Cubic.family", "Cubic.everyWidth",
)]


class Poly(tuple):
    """Low degree first. Every sign comparison must hold even for real n >= 0."""

    def __new__(cls, *a):
        while len(a) > 1 and not a[-1]:
            a = a[:-1]
        return super().__new__(cls, a or (0,))

    def __call__(self, n):
        return sum(x * n**i for i, x in enumerate(self))

    def __add__(self, b):
        if isinstance(b, int):
            return Poly(self[0]+b, *self[1:])
        size = max(len(self), len(b))
        xs = tuple(self)+(0,)*(size-len(self))
        ys = tuple(b)+(0,)*(size-len(b))
        return Poly(*(x+y for x, y in zip(xs, ys)))

    __radd__ = __add__

    def __neg__(self):
        return Poly(*(-x for x in self))

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return -self + b

    def __mul__(self, b):
        if isinstance(b, int):
            return Poly(*(x*b for x in self))
        out = [0]*(len(self)+len(b)-1)
        for k, x in enumerate(self):
            for i, y in enumerate(b):
                out[k+i] += x*y
        return Poly(*out)

    __rmul__ = __mul__

    def sign(self):
        if self == (0,):
            return 0
        if self[0] > 0 and min(self) >= 0:
            return 1
        if self[0] < 0 and max(self) <= 0:
            return -1
        raise ValueError(f"sign not certified for {self}")


def divide(z, m):
    """Produce q,r with z=m*q+r, 0 <= r < m on the whole parameter range."""
    check(len(m) == 2 and m[0] > 0 and m[1] > 0, "positive linear divisor")
    q, w = Poly(), z
    while len(w) > 2:
        a, rem = divmod(w[-1], m[1])
        check(not rem, "nonintegral leading coefficient")
        term = Poly(*(0,)*(len(w)-2), a)
        q, w = q+term, w-m*term
    q += w[0]//m[0]
    r = z-m*q
    check(min(r) >= 0 and min(m-1-r) >= 0, f"remainder {r} mod {m}")
    return q, r


def step(s, b, m):
    """Authorize only the three regions proved in CarryInterior.lean."""
    h, l, a, f, u, v = s
    for t in range(2):
        y = l-v+b*t
        if y.sign() < 0 or (2*b-2-y).sign() < 0:
            continue
        for w in range(2):
            high = y-b*u+w
            if high.sign() < 0 or (b-1-high).sign() < 0:
                continue
            if y == (0,) and a == (0,):
                if f != (0,):
                    continue
                x, c = Poly(), Poly()
            elif y == 2*b-2 and a == m-1:
                if f != m-1:
                    continue
                x, c = 2*b-2, m-1
            else:
                check(min(y+2-m) >= 0 and min(2*b-y-m) >= 0 and (y-b+1).sign(),
                      f"boundary not covered for {s}, y={y}")
                x, c = divide(y+2*b*a-f, m)
            low = x-h
            if low.sign() >= 0 and (b-1-low).sign() >= 0:
                yield high, low, c, a, w, t


def explore(c):
    half = Poly({1: 2, 3: 8, CUBIC: 4}[c], 1)
    m = 2*half
    b = (m+3 if c == CUBIC else c)*half*(2*m+1)-1
    start = (Poly(1), Poly(), Poly(), Poly(), 1, 0)
    rows = {}
    todo = [start]
    for state in todo:
        rows[state] = tuple(step(state, b, m))
        for t in rows[state]:
            if t not in todo:
                todo.append(t)
    return b, m, rows


def explicit(c, p):
    """Direct single-column inversion including the three small cases of c=3."""
    m = 1 << (p-1)
    b = (m+3 if c == CUBIC else c)*m*(2*m+1)//2 - 1
    rows = {}
    todo = [shift_visits.START]
    for s in todo:
        rows[s] = tuple(shift_visits.invert(s, b, p, 0))
        for t in rows[s]:
            if t not in todo:
                todo.append(t)
    return b, m, rows


def concrete(symbolic, n):
    b, m, rows = symbolic

    def at(s):
        h, l, a, f, u, v = s
        return h(n), l(n), a(n), f(n), u, v

    return b(n), m(n), {at(s): tuple(at(t) for t in row) for s, row in rows.items()}


def specialize(c, p):
    check(c in (1, 3, CUBIC) and p >= (2 if c == 3 else 3), "family")
    if (c == 3 and p <= 4) or (c == CUBIC and p == 3):
        return explicit(c, p)
    s = explore(c)
    return concrete(s, (1 << (p-2)) - s[1][0]//2)


def certify(c, symbolic):
    b, m, rows = symbolic
    # No testing at particular values is needed to compare labels or to
    # reflect a cut. Digit polynomials never cross, and neither do codes.
    for i in (0, 2):
        labels = {x for s in rows for x in s[i:i+2]}
        for x in labels:
            for y in labels:
                if x != y:
                    (x-y).sign()
    for s in rows:
        for x, upper in zip(s[:4], [b, b, m, m]):
            check(min(x) >= 0 and min(upper-x-1) >= 0, "state out of bounds")
        for a in s[2:4]:
            (2*a-m).sign()
    for p in range(m[0].bit_length(), 13):
        b0, m0, raw = explicit(c, p)
        u, v, actual = concrete(symbolic, m0//2-m[0]//2)
        check((b0, m0) == (u, v) and raw.keys() == actual.keys() and
              all(sorted(raw[s]) == sorted(actual[s]) for s in raw),
              f"independent bitwise inversion at base {b0}")
    return concrete(symbolic, 0)


def live_graph(c, b, m, rows):
    reflect = shift_visits.reflected
    live = {s: tuple(t for t in row if reflect(t) in rows)
            for s, row in rows.items() if reflect(s) in rows}
    start = shift_visits.START
    for s, row in live.items():
        check(len(row) == len(set(row)), "repeated edge")
        for t in row:
            check(reflect(s) in live[reflect(t)], "broken reflection")
    # On this first pair all steps except the first have a carry.
    check({(s[1], s[2]) for s in live[start]} ==
          {(b//m-1, m//2-1)}, "first pair")
    if c == 1:
        check(all(a < m//2 for _, _, a, *_ in live), "step one not forced")
    else:
        # Even if we drop the reflection condition on a whole path, it
        # cannot reach the other end using only zero first-step carries.
        reach = [start]
        for s in reach:
            reach.extend(t for t in live[s] if t[2] < m//2 and t not in reach)
        check(reflect(start) not in reach, "step one can be palindromic")
    return live


def machine(live):
    """Read an ordered pair (high, low) per letter. Accept even or odd centers."""
    reflect = shift_visits.reflected
    subsets = [frozenset([shift_visits.START])]
    edges, finals = [], []
    for subset in subsets:
        even = sum(s == reflect(s) for s in subset)
        odd = sorted(s[0] for s in subset if reflect(s) in live[s])
        check(even <= 1 and len(odd) <= 1, "center not uniquely recoverable")
        finals.append((even, odd[0] if odd else None))
        letters = {}
        for s in subset:
            for t in live[s]:
                letters.setdefault((s[0], t[1]), set()).add(t)
        row = {}
        for letter, states in sorted(letters.items()):
            new = frozenset(states)
            if new not in subsets:
                subsets.append(new)
            row[letter] = subsets.index(new)
        edges.append(row)
    classes = [0]*len(edges)
    while True:
        seen = {}
        ids = []
        for end, row in zip(finals, edges):
            key = end, tuple((label, classes[j]) for label, j in row.items())
            ids.append(seen.setdefault(key, len(seen)))
        if ids == classes:
            break
        classes = ids
    out, ends = [], []
    for group in range(len(seen)):
        i = ids.index(group)
        row = {k: ids[j] for k, j in edges[i].items()}
        for side in (0, 1):
            check(len({k[side] for k in row}) == len(row), "one-sided ambiguity")
        check(0 not in row.values(), "initial state revisited")
        out.append(row)
        ends.append(finals[i])
    labels = [k for row in out[1:] for k in row]
    check(len(labels) == len(set(labels)), "ambiguous internal label")
    return out, ends


def table(c, p):
    """Return (base, transitions, centers) for arbitrary allowed c and p."""
    b, m, rows = specialize(c, p)
    return (b, *machine(live_graph(c, b, m, rows)))


def complete(c, p, digits, low=False, odd=False):
    """Finish a high half or a low half supplied outside first. None on failure."""
    b, edges, ends = table(c, p)
    state, left, right = 0, [], []
    for x in digits:
        options = [(pair, j) for pair, j in edges[state].items() if pair[int(low)] == x]
        if not options:
            return None
        ((h, l), state), = options
        left.append(h)
        right.append(l)
    even, center = ends[state]
    if (odd and center is None) or (not odd and not even):
        return None
    return b, left+([center] if odd else [])+right[::-1]


def counts(edges, ends, length):
    row = [1]+[0]*(len(edges)-1)
    sizes = []
    for _ in range(length//2+1):
        sizes += [sum(x for x, (ok, _) in zip(row, ends) if ok),
                  sum(x for x, (_, d) in zip(row, ends) if d is not None)]
        nxt = [0]*len(row)
        for x, adj in zip(row, edges):
            for j in adj.values():
                nxt[j] += x
        row = nxt
    return sizes[:length+1]


def ranks(edges, ends):
    """Sharp thresholds for full rank in the paired order."""
    target = set(range(1, len(edges)))

    def threshold(s, advance):
        for i in range(len(edges)*2):
            nxt = advance(s)
            if s == nxt:
                check(s == target, "rank plateau smaller than predicted")
                return i
            s = nxt
        raise ValueError("rank did not stabilize")

    fwd = threshold({0}, lambda s: {j for i in s for j in edges[i].values()})
    lengths = []
    for bit in (0, 1):
        ok = {i for i, (e, d) in enumerate(ends) if (d is not None if bit else e)}
        back = threshold(ok, lambda s: {i for i in target if s.intersection(edges[i].values())})
        check(len(ok) < len(target), "zero pairs shortcut")
        lengths.append(2*(fwd+back)+bit)
    return fwd, lengths


# Denominators in z^2, ascending powers. Numerators are recovered below.
DEN = {
    CUBIC: (1, -1, 0, 0, 0, 0, -1),
    1: (1, -1, 0, -1, 1, -1, -1, 0, 0, 1),
    3: (1, -2, 2, -2, 0, 0, -1),
    53: (1, -2, 1, 0, -2, 1, -3, 4, 2, 1, 4, -1, 0, 1, -2, -1, 0, -1, 0, -1, -1),
}


def fraction(key, size, a):
    q = DEN[key]
    # For each parity the residual after the numerator ends is a fixed
    # coordinate of a size-dimensional matrix orbit. Cayley-Hamilton.
    check(len(a) >= 2*(len(q)+size), "too few coefficients")
    prod = [sum(x*a[i-2*j] for j, x in enumerate(q) if 2*j <= i)
            for i in range(len(a))]
    check(not any(prod[2*len(q):]), "recurrence failed")
    num = {str(i): x for i, x in enumerate(prod) if x}
    return {"numerator": num, "denominator_in_z_squared": list(q)}


def fibonacci(width):
    """Counts for c=3 outside base 53. These formulas start at width two."""
    k, bit = divmod(width, 2)
    if not k:
        return 0
    x, y = 0, 1
    for _ in range(k):
        x, y = y, x+y
    if bit:
        q, r = divmod(2*y-x+(3, -1, -3, 1)[k % 4], 5)
    else:
        q, r = divmod(y-x+(1, 0, -1, -1, 0, 1)[k % 6], 2)
    check(not r, "fractional count")
    return q


def blocks(b, m):
    half = Poly(*(x//2 for x in m)) if isinstance(m, Poly) else m//2
    check(2*half == m, "even scale")
    s = m*m+7*half
    w = s-m-1
    one = Poly(1) if isinstance(m, Poly) else 1
    h = [one, one, s, b-w-1, w-1, b-s-1]
    return h, [b-1-x for x in h]


def concatenate(b, head, runs):
    """Build a symmetric string of complementary packets as in Packets.transport."""
    check(b >= 2 and head and head[0] > 0 and all(0 <= x < b for x in head), "head")
    check(len(runs) % 2 and runs == runs[::-1] and min(runs) >= 0, "symmetric runs")
    tail = [b-1-d for d in head]
    result = []
    for i, k in enumerate(runs):
        if i % 2:
            result += [0]*k
        else:
            result += list(head) + [b-1]*k + tail
    return result


def packets(b, m):
    """The entire cubic automaton, read by alternating six-pair blocks."""
    h, l = blocks(b, m)
    edges = [{pair: i+1} for i, pair in enumerate(zip(h+l, reversed(h+l)))]
    ends = [(0, None)]*13
    zero = b-b
    edges[6][b-1, b-1] = 6
    edges.append({(zero, zero): 12, **edges[0]})
    ends[6] = (1, b-1)
    ends[12] = (1, zero)
    return edges, ends


def verify_case(c, p):
    symbolic = None
    if c == 1 or (c == 3 and p >= 5) or (c == CUBIC and p >= 4):
        symbolic = explore(c)
        b, m, rows = certify(c, symbolic)
    else:
        b, m, rows = explicit(c, p)
    check(m == 1 << (p-1), "representative")
    live = live_graph(c, b, m, rows)
    edges, ends = machine(live)
    fwd, threshold = ranks(edges, ends)
    sizes = counts(edges, ends, 200)
    minimum = {1: 10, 3: 7, CUBIC: 12}[c]
    check(all(bool(n) == (i >= minimum or c == 1 and i in (5, 6, 8))
              for i, n in enumerate(sizes)), "width set")
    gf = fraction(53 if b == 53 else c, len(edges), sizes)
    if c == 3 and b != 53:
        # For k>=1 the difference obeys a recurrence of degree at most
        # len(edges)+2+period, for each parity separately.
        check(sizes == [fibonacci(i) for i in range(201)], "closed forms")
    if c == CUBIC:
        check((edges, ends) == packets(b, m), "six-digit blocks")
        if symbolic:
            # Check the formula on the polynomial labels as well.
            base, scale, _ = symbolic
            alphabet = {x[0]: x for s in symbolic[2] for x in s[:2]}
            poly_edges = [{(alphabet[h], alphabet[l]): j for (h, l), j in row.items()}
                          for row in edges]
            poly_ends = [(ok, alphabet.get(d)) for ok, d in ends]
            check((poly_edges, poly_ends) == packets(base, scale),
                  "symbolic six-digit blocks")
    case = {
        "factor": c, "delay": p, "all_larger_delays": symbolic is not None,
        "base": b, "reachable": [len(rows), sum(map(len, rows.values()))],
        "live": [len(live), sum(map(len, live.values()))],
        "palindrome_times_before_shift": [1] if c == 1 else [],
        "count_200": str(sizes[200]), "count_series": gf,
        "paired_rank": len(edges)-1, "prefix_pairs": fwd,
        "first_full_even_odd": threshold,
        "states": [
            {"even": bool(e), "odd": d, "edges": [[h, l, j] for (h, l), j in row.items()]}
            for (e, d), row in zip(ends, edges)
        ],
    }
    if symbolic:
        polys = {x for s in symbolic[2] for x in s[:2]}
        alphabet = {x for row in edges for pair in row for x in pair}
        case["digit_polynomials"] = {str(x[0]): list(x) for x in sorted(polys)
                                     if x[0] in alphabet}
    return case


def verify():
    work = [(1, 3), (3, 2), (3, 3), (3, 4), (3, 5), (CUBIC, 3), (CUBIC, 4)]
    cases = [verify_case(c, p) for c, p in work]
    return {"statement": "T_b^p(x) = b*x, b = factor*m*(2*m+1)/2-1, m = 2^(p-1)",
            "polynomial_variable": "2^(p-2) - 2^(delay-2), coefficients low first",
            "cases": cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    data = verify()
    store(REPORT, data, args.write)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
    print("All delays and widths verified. Sharp paired ranks",
          [z["paired_rank"] for z in data["cases"]])


if __name__ == "__main__":
    main()
