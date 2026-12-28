"""Fixed round count and a changing carry record at equal growth intervals."""
from __future__ import annotations

import argparse
from hashlib import sha256
from math import ceil, gcd, lcm
from itertools import product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import cadence, primitive_spacing as seed, uniform_spacing as uniform  # noqa: E402
from scripts.seven_exterior import native  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

ENGINE = ROOT/"build/native/phase_spacing"
REPORT = ROOT/"results/phase_spacing.json"


def score(s, d, word):
    """The divisor saved by a binary turn at the last layer."""
    check(s >= 2 and d >= 2 and set(word) == {0, 1}, "nonconstant word")
    a = 1 << s
    q = a**len(word)-1
    f = cadence.lift((a,)*len(word), word)[0]
    return gcd(pow(a-1, d-1, q)*f + (-1)**(d-1)*(q//(a-1)), q)


def spacing(s, d, word):
    a = 1 << s
    return (a**len(word)-1)*(a-1)**(d-1)//score(s, d, word)


def complete(a, turns):
    """Read the base progression from the actual integer-offset congruences."""
    p = len(turns[0])
    ys = list(uniform.offsets(a, turns))
    masks = [tuple(l//2 for l in row) for row in turns]
    bits = [tuple(row[i-1]%2 for i in range(p)) for row in turns]
    zero = (0,)*p
    records = []
    for j in range(len(turns)-1):
        prev = bits[j-1] if j else zero
        low = masks[j-1] if j else zero
        k = tuple(a*(prev[i]+bits[j][i])+low[i]+masks[j+1][i] for i in range(p))
        records.append((k, turns[j]))
    residue, gap = list(cadence.prefixes((a,)*p, records))[-1]
    check(gap == lcm(*(v.denominator for row in ys[:-1] for v in row)), "slope denominator")
    xi = (ys[-2][0]+ys[-1][0])/2
    return (a,)*p, bits[:-1], records, (xi.numerator, xi.denominator), residue, gap


def triple(d):
    """Simultaneous extension of the exceptional phase in two and three layers."""
    check(d in (2, 3), "depth")
    turns = [(1, 1, 1), (2, 2, 3), (2, 2, 4), (1, 4, 5)]
    data = complete(4, turns[:d+1])
    check(data[-2:] == ((2, 21) if d == 2 else (23, 147)), "exception")
    return data


def construct(s, d, word):
    """Only the last turn varies. The first change can occur earlier for triple(3)."""
    word = tuple(word)
    z = score(s, d, word)
    a, p = 1 << s, len(word)
    check(a > 4 or p%3 or p == 3, "use a three-round word")
    den = a-1
    rows = list(seed.slopes((a,), d-1))
    turns = [(l[0],)*p for _, l in rows]
    alpha = list(uniform.offsets(a, turns))[-1][0]
    r = ceil(a*alpha/2)
    turns.append(tuple(2*r+bit for bit in word))
    if a == 4:
        if p == 3 and d == 2 and sum(word) == 1:
            shift = (2-word.index(1)) % p
            middle = tuple((2, 2, 4)[(i+shift) % p] for i in range(p))
        else:
            # Odd C makes floor((C+bit)/2) increase by exactly the bit.
            floor = (a*(2*r-a*alpha)+1)/den
            first = 2*int((floor+1)//2)+1
            middle = tuple(first+bit for bit in word)
    else:
        # A rotation of the word on the extra row solves the last congruence.
        total = (a**p-1)//den
        f = cadence.lift((a,)*p, word)[0]
        _, _, records, _, b0, step = complete(a, turns)
        prev = 0
        for k, turn in records:
            prev, rem = divmod(b0*turn[0]-k[0]-a*prev, den)
            check(rem == 0, "earlier offset")
        check(b0 % den == 2 and step == den**(d-1), "earlier layers")
        constant = a*(turns[-2][0] % 2)+turns[-2][0]//2
        residue = total*(2*r*b0-a*prev-constant-2)+(b0-1)*f
        shift = next((i for i in range(p) if (residue-pow(a, i, z)*f) % z == 0), None)
        check(shift is not None, "no rotation")
        middle = tuple(4+2*word[(i+shift) % p] for i in range(p))
    data = complete(a, turns+[middle])
    check(data[-1] == spacing(s, d, word), "last-layer spacing")
    return data


def pair(s, d, rounds, data, factor=None):
    if factor is None:
        factor = (1 << ((s+1)*rounds+s+d+12))*((1 << (s*len(data[0])))-1)
    return uniform.check_pair(s, d, rounds, data, factor)


def three(s, d):
    a = 1 << s
    den = a-1
    if (s, d) == (2, 3):
        return 147
    extra = 3 if d == 2 and den%3 == 0 and den%9 else 1
    return den**d*(a*a+a+1)//(gcd(den, 3)*extra)


def necklace_count(g):
    # Sum over the fixed points of every rotation. Exclude the constant words.
    return sum(1 << gcd(k, g) for k in range(g))//g-2


def scan(jobs, engine=ENGINE):
    if not jobs:
        return []
    request = "".join(f"{s} {d} {g}\n" for s, d, g in jobs)
    out = native(engine, [], request, None)
    results = []
    for (s, d, g), row in zip(jobs, out.splitlines(), strict=True):
        *fields, bits = row.split()
        u, v, n, count, ties, divisor = map(int, fields)
        check((u, v, n) == (s, d, g) and len(bits) == g, "scan order")
        check(count == necklace_count(g) and 0 < ties <= count, "necklace count")
        word = tuple(map(int, bits))
        check(score(s, d, word) == divisor, "claimed saving")
        results.append((count, ties, divisor, word))
    return results


def direct(s, d, g):
    """Independent small scan of all words by solving the offset recurrences."""
    a = 1 << s
    den = a-1
    alpha = list(seed.slopes((a,), d-1))[-1][0][0]
    q = a**g-1
    best, ties, count = None, 0, 0
    for w in product((0, 1), repeat=g):
        if min(w) == max(w) or any(w[i:]+w[:i] < w for i in range(1, g)):
            continue
        count += 1
        value = 0
        for bit in w:
            value = value*a + bit*den**(d-1)-a*alpha
        # Reduce y_(d,0) modulo one, adjoining all earlier denominators.
        scale = q*den**(d-1)
        m = lcm(den**(d-1), scale//gcd(value, scale))
        if best is None or m < best:
            best, first, ties = m, w, 0
        ties += m == best
    return count, ties, scale//best, first


def optimal(s, d, g, engine=ENGINE):
    """Return the minimum and a compatible construction for g rounds."""
    check(s >= 2 and d >= 2 and g >= 2, "no varying records")
    if g%3 == 0 and (s, d) == (2, 2):
        return 21, triple(2)
    if g%2 == 0:
        a = 1 << s
        return (a+1)*(a-1)**d, uniform.build(s, d, 2)
    if g%3 == 0:
        if (s, d) == (2, 3):
            return 147, triple(3)
        word = min(((0, 0, 1), (0, 1, 1)), key=lambda w: spacing(s, d, w))
        return three(s, d), construct(s, d, word)
    word = scan([(s, d, g)], engine)[0][-1]
    return spacing(s, d, word), construct(s, d, word)


def verify(engine=ENGINE):
    jobs = [(s, d, g) for s in (2, 3, 4, 6, 10, 12) for d in (2, 3, 5)
            for g in range(2, 14)]
    words = sum(1 << g for _, _, g in jobs)
    small = scan(jobs, engine)
    for args, row in zip(jobs, small, strict=True):
        check(row == direct(*args), "independent binary scan")
    digest, cases = sha256(), 0

    def run(s, d, g, gap, data):
        nonlocal cases
        b, x = pair(s, d, g, data)
        check(b[1]-b[0] == gap, "base spacing")
        check(any(len(set(l)) > 1 for _, l in data[2]), "unchanged record")
        digest.update(repr((s, d, g, b, x)).encode()+b"\n")
        cases += 1

    for s in (2, 3, 4, 6, 8, 10):
        for d in (2, 3, 4, 7, 11):
            for g in (2, 3, 5, 6, 7, 9, 11, 13):
                run(s, d, g, *optimal(s, d, g, engine))
    # Exercise composite lengths and large factors shared with D.
    for s, d, g, weight in [(4, 2, 25, 1), (4, 3, 25, 2), (6, 3, 9, 1),
                             (8, 2, 15, 8), (3, 4, 49, 4), (6, 2, 21, 2)]:
        w = (0,)*(g-weight)+(1,)*weight
        run(s, d, g, spacing(s, d, w), construct(s, d, w))
    table = []
    jobs = [(2, 2, g) for g in (2, 3, 5, 7, 11, 13, 17, 19, 23, 25)]
    jobs += [(4, 2, 5), (4, 2, 25), (5, 3, 11), (6, 2, 13), (10, 2, 11)]
    for (s, d, g), (total, ties, z, w) in zip(jobs, scan(jobs, engine), strict=True):
        gap = spacing(s, d, w)
        run(s, d, g, gap, construct(s, d, w))
        table.append(dict(ordinary=s, depth=d, rounds=g, necklaces=total, maximizing=ties,
                          score=z, word="".join(map(str, w)), gap=gap))
    examples = []
    for d, offset in ((2, 3), (3, 0)):
        data = triple(d)
        b, x = pair(2, d, 3, data, offset)
        examples.append(dict(gap=b[1]-b[0], bases=b, digits=list(map(list, x)),
                             records=[list(map(list, row)) for row in data[2]]))
    return dict(small_scans=len(small), independent_words=words, pairs=cases, sha256=digest.hexdigest(),
                table=table, examples=examples)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, default=ENGINE)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--pair", nargs=3, type=int, metavar=("S", "D", "G"))
    args = parser.parse_args()
    if args.pair:
        s, d, g = args.pair
        gap, data = optimal(s, d, g, args.engine)
        b, x = pair(s, d, g, data)
        check(gap == b[1]-b[0], "gap")
        print("gap", gap)
        for base, digits in zip(b, x, strict=True):
            print(base, *digits)
        return
    data = verify(args.engine)
    store(REPORT, data, args.write)
    print("Verified", data["small_scans"], "scans and", data["pairs"], "pairs")


if __name__ == "__main__":
    main()
