"""Sharp spacings between bases whose reverse-and-add ends have the same carries."""
from __future__ import annotations

import argparse
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import cadence, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402


MODULES = ("CadenceRoot", "CadenceRepeat", "CadenceCode", "CadencePrefix",
           "CadenceColumns", "CadenceTurn", "CadenceLift", "CadenceBound", "CadenceOrder",
           "CadenceDivisor", "CadencePascal", "CadenceMultiple", "CadenceFold",
           "CadenceScale", "CadenceGain", "CadenceRotations", "CadenceFactors", "CadencePrimitive")
KEYS = ["Cadence."+name for name in (
    "Columns.primitive", "Columns.narrow", "Readout.power", "Readout.primitive",
    "Rhythm.witness", "Rhythm.missing", "Rhythm.alphabet", "Rhythm.uniqueGap",
    "Arithmetic.detect", "Gain.lift", "Gain.exactFactor", "Gain.columns", "Gain.spacing",
    "Scale.factor", "Scale.higher", "Pascal.leading", "Record.folded",
    "Pascal.Near.cover", "Pascal.Near.next", "Pascal.Near.grouped",
)]
LEAN = ROOT/"results/primitive_spacing_lean.json"
REPORT = ROOT/"results/primitive_spacing.json"


def slopes(a, d):
    """Offset slopes in units of 1/D^j and the integer turns L."""
    g = len(a)
    den = prod(a)-1
    y = cadence.lift(a, (1,)*g)
    check(d > 0 and gcd(den, g*y[0]) == 1, "need a unit first slope and group count")
    yield y, (1,)*g
    q = den
    for _ in range(1, d):
        shift = 0
        for v, z in zip(a, y, strict=True):
            shift = v*(shift+z)
        modulus = den*q
        for trial in range(g+1):
            z = (-shift) % q + trial*q
            row, turns = [], []
            for v, old in zip(a, y, strict=True):
                row.append(z)
                carry, z = divmod(v*(z+den*old), modulus)
                check(0 <= carry < 2*v, "turn range")
                turns.append(carry)
            check(z == row[0], "turn closure")
            if all(2*min(t, modulus-t) >= q for t in row):
                break
        else:
            raise ValueError("no interior lift")
        y, q = tuple(row), modulus
        yield y, tuple(turns)


def middle(s, tail, modulus):
    """Pick the middle digit in the limit of large bases.
    Avoid every boundary where a carry can change, including internal pairs.
    """
    p = sum(s)+len(s)
    size = 1 << (p+1+(16*p*(p+1)).bit_length())
    scale = size*modulus
    margin = 32*p*(p+1)
    for i in range(size):
        # An odd stride permutes the grid. Begin where the first
        # growth has center pair sum 1/2 in normalized units.
        k = ((size >> (s[0]+2)) + i*((size//3) | 1)) % size
        word = [k*modulus]
        outer = []
        for group, n in enumerate(s):
            mask = 0
            for t in range(n+1):
                sums = [x+y for x, y in zip(word, reversed(word))]
                word = [x % scale for x in sums]
                if margin*min(min(word), scale-max(word)) < scale:
                    break
                if t < n:
                    mask = 2*mask + sums[0]//scale
                else:
                    word.insert(0, tail[(group+1) % len(s)]*size)
            else:
                outer.append(mask)
                continue
            break
        else:
            return (k, size), tuple(outer)
    raise ValueError("grid exhausted")


def construct(s, d):
    """Return multipliers, carries, middle fraction and a progression of bases."""
    check(len(s) >= 1 and all(t >= 1 for t in s) and max(s) >= 2 and d >= 1, "shape")
    a = tuple(1 << t for t in s)
    den, g = prod(a)-1, len(s)
    rows = list(slopes(a, d))
    turns = [t for _, t in rows]
    modulus = den**d
    frac, last = middle(s, rows[-1][0], modulus)
    r = [tuple(t//2 for t in row) for row in turns]+[last]
    f = [tuple(row[i-1] % 2 for i in range(g)) for row in turns]
    records = []
    for j in range(d):
        k = tuple(a[i]*(f[j][i]+(f[j-1][i] if j else 0)) +
                  (r[j-1][i] if j else 0)+r[j+1][i] for i in range(g))
        records.append((k, turns[j]))
    res, step = tuple(cadence.prefixes(a, records))[-1]
    check(step == modulus, "maximal modulus")
    return a, f, records, frac, res, step


def instantiate(info, b):
    a, f, records, (k, size), res, step = info
    check(b > 1 and b % step == res, "wrong residue")
    den = prod(a)-1
    z = (0,)*len(a)
    high, low = [], []
    for j, (K, L) in enumerate(records):
        high.append(z[0]+f[j][0])
        values = cadence.lift(a, [b*l-v*x-c for l, v, x, c in zip(L, a, z, K, strict=True)])
        z = tuple(t//den for t in values)
        check(all(y*den == x for x, y in zip(values, z)), "integral offset")
        low.append(z[0]+(f[j-1][0] if j else 0))
    return tuple([*high, b*k//size, *reversed(low)])


def value(b, digits):
    n = 0
    for x in digits:
        n = b*n+x
    return n


def check_word(b, word, s):
    """Recover the actual overflow bits and both carry fronts, without using slopes."""
    check(word[0] and all(0 <= v < b for v in word), "not a digit word")
    d, x = len(word)//2, word
    events = []
    for bit in "".join("0"*n+"1" for n in s):
        c, out = [0], []
        for h, l in zip(x, reversed(x)):
            t, v = divmod(h+l+c[-1], b)
            c.append(t)
            out.append(v)
        check(c[-1] == int(bit), "wrong time schedule")
        events.append((tuple(c[:d+1]), tuple(c[-1:-d-2:-1])))
        if c[-1]:
            out.append(1)
        nxt = tuple(reversed(out))
        check(value(b, x)+value(b, reversed(x)) == value(b, nxt), "integer addition")
        x = nxt
    check(word[:d] == x[:d] and word[-d:] == x[-d:], "end match")
    return events


def records_from(events, s, d):
    """Read the weighted sums from carries, beginning with the last growth."""
    rows = []
    for j in range(d):
        k, l, t = [], [], 0
        for gap in s:
            e, f = events[t-1]
            u, v = e[j]+f[j], e[j+1]-f[j]
            for c, r in events[t:t+gap]:
                u = 2*u + c[j]+r[j+1]
                v = 2*v + c[j+1]+r[j]
            k.append(u)
            l.append(v+events[t+gap][1][j])
            t += gap+1
        rows.append((tuple(k), tuple(l)))
    return rows


def samples(s, d, factor=None):
    """One attainable pair with the smallest possible positive gap.
    The conservative threshold can be lowered in individual examples.
    """
    info = construct(s, d)
    res, step = info[-2:]
    if factor is None:
        p = sum(s)+len(s)
        threshold = (1 << (p+d+12))*p*(p+1)*(prod(info[0])-1)
        factor = (threshold+step-1)//step
    bases = [res+factor*step, res+(factor+1)*step]
    words = [instantiate(info, b) for b in bases]
    events = [check_word(b, w, s) for b, w in zip(bases, words)]
    check(events[0] == events[1], "different carry fronts")
    check(records_from(events[0], s, d) == info[2], "predicted and actual records")
    check(step == (prod(info[0])-1)**d, "incorrect gap")
    return bases, words


def parts(n):
    """Ordered gaps. A growth uses one of the n steps."""
    if n == 0:
        yield ()
    for k in range(2, n+1):
        for q in parts(n-k):
            yield (k-1,)+q


def verify():
    counts = {}
    prim = eligible = cases = multipliers = 0
    output = sha256()
    depths = (1, 2, 3, 4, 8)
    for p in range(3, 17):
        count = 0
        for s in parts(p):
            if max(s) == 1:
                continue
            a = tuple(1 << t for t in s)
            den, order, part = cadence.parameters(a)
            num = cadence.lift(a, (1,)*len(s))[0]
            if all(s[i:]+s[:i] != s for i in range(1, len(s))):
                check(order > len(s) and den > gcd(den, len(s)*num), "primitive rotation")
                prim += 1
                multipliers += int(part == 1)
            if part != den:
                continue
            count += 1
            for d in depths:
                bases, words = samples(s, d)
                output.update(repr((s, d, bases, words)).encode()+b"\n")
                cases += 1
        counts[str(p)] = count
        eligible += count
    examples = []
    for s, d in [((2,), 4), ((2, 1), 3), ((4, 1, 2), 2)]:
        bases, words = samples(s, d, 1)
        examples.append(dict(gaps=list(s), depth=d, bases=bases, words=list(map(list, words)),
                             inputs=[value(b, w) for b, w in zip(bases, words)]))
    longer = []
    for s, d in [((2,), 256), ((2, 1), 128), ((4, 1, 2), 64)]:
        bases, words = samples(s, d)
        longer.append(dict(gaps=list(s), depth=d, gap=bases[1]-bases[0],
                           digits_sha256=sha256(repr(words).encode()).hexdigest()))
    return dict(primitive=prim, primitive_without_coprime_part=multipliers,
                eligible=eligible, by_period=counts, depths=list(depths),
                pairs=cases, cases_sha256=output.hexdigest(), examples=examples, longer=longer)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = verify()
    store(REPORT, data, args.write)
    print("Verified", data["pairs"], "pairs for", data["eligible"], "ordered schedules")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
        inputs = [Path("formal")/(name+".lean") for name in MODULES]
        proof["inputs"] = {str(p): sha256((ROOT/p).read_bytes()).hexdigest() for p in inputs}
        store(LEAN, proof, args.write)
        print("Checked", proof["declarations_checked"], "declarations")


if __name__ == "__main__":
    main()
