"""Recover radices from the carries of nonalternating growing-word returns."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
import lzma
from math import gcd
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_seeds, proof_replay  # noqa: E402
from scripts.one_run_catalog import catalogue  # noqa: E402
from scripts.return_seeds import check, read_chunks, store  # noqa: E402


MODULES = ("CadenceRoot", "CadenceRepeat", "CadenceCode", "CadencePrefix",
           "CadenceColumns", "CadenceTurn", "CadenceLift", "CadenceBound", "CadenceOrder",
           "CadenceDivisor", "CadenceEnds", "CadenceMargin")
KEYS = ["Cadence."+name for name in (
    "Columns.determine", "Columns.ceiling", "Columns.identify", "Columns.separation",
    "Columns.precision", "Columns.correction", "Columns.transport", "Columns.first",
    "Contrast.origin", "Contrast.three", "Contrast.alphabet", "Contrast.bound", "Contrast.wide",
    "Contrast.separate", "Contrast.apart", "Contrast.whole", "Contrast.band", "Contrast.small",
    "Readout.rule", "Readout.margin", "Readout.residual", "Record.advance",
    "Rhythm.transfer", "Rhythm.around", "escape", "retreat",
    "UnitAt.powers", "Record.factor", "Readout.progression", "Readout.integral",
    "Ends.bound", "Ends.restart", "Stream.stable", "Stream.persist", "Columns.block",
)]
LEAN = ROOT/"results/cadence_lean.json"
REPORT = ROOT/"results/cadence.json"
CAP = 10**10


def groups(bits):
    """Return growth indices, intervening ordinary rows and their multipliers."""
    p = len(bits)
    starts = [i for i, v in enumerate(bits) if v == "1"]
    check(set(bits) == {"0", "1"} and 2*len(starts) < p and "11" not in bits*2, "schedule")
    parts = [tuple(j % p for j in range(i+1, t))
             for i, t in zip(starts, starts[1:]+[starts[0]+p], strict=True)]
    return starts, parts, tuple(1 << len(part) for part in parts)


def lift(a, f):
    """D*y_i for the unique cyclic solution a_i*y_i - y_(i+1) = f_i."""
    g = len(a)
    n = 0
    for r, v in zip(a, f, strict=True):
        n = r*n+v
    den = denominator(a)
    y = []
    for j in range(g):
        y.append(n)
        n = a[j]*n-den*f[j]
    check(n == y[0], "cyclic solve")
    return tuple(y)


def denominator(a):
    m = 1
    for r in a:
        m *= r
    return m-1


def parameters(a):
    """Order of the first row and the part of D prime to g*A_0."""
    check(a and all(r >= 2 and r & (r-1) == 0 for r in a) and max(a) > 2, "multipliers")
    g, den = len(a), denominator(a)
    init = lift(a, [1]*g)
    order = den // gcd(den, *init)
    check(order >= 3 and order % 2 == 1, "odd initial denominator")
    part = den
    while (d := gcd(part, g*init[0])) != 1:
        part //= d
    return den, order, part


def equation(a, records, s):
    """Recover b from equal offsets at s and len(records), without a size bound."""
    g = len(a)
    check(0 <= s < len(records), "depths")
    den, _, _ = parameters(a)
    scale = 1
    slope = intercept = (0,)*g
    for j, (K, L) in enumerate(records):
        check(len(K) == len(L) == g and (j or all(v == 1 for v in L)), "row")
        if j == s:
            first = slope, intercept
        slope = lift(a, [scale*L[i]-a[i]*slope[i] for i in range(g)])
        intercept = lift(a, [-scale*K[i]-a[i]*intercept[i] for i in range(g)])
        scale *= den
    ratio = den**(len(records)-s)
    u = [slope[i]-ratio*first[0][i] for i in range(g)]
    v = [ratio*first[1][i]-intercept[i] for i in range(g)]
    j = next((i for i, x in enumerate(u) if x), None)
    check(j is not None, "repeated slope")
    b, remainder = divmod(v[j], u[j])
    check(2 <= b and remainder == 0 and all(b*x == y for x, y in zip(u, v)),
          "no common integral radix")
    check(b <= 6*((1 << s)+(1 << len(records))-2)*scale, "ceiling")
    return b, u, v


def prefixes(a, records):
    """The exact progression making every offset integral.

    At each depth the free integer q gives b = residue + step*q. The current
    offsets are values[i] + changes[i]*q. Integrality of the next offset at
    group zero implies it in the entire turn, by the forward recursion.
    """
    g = len(a)
    den, order, part = parameters(a)
    residue, step = 0, 1
    values = changes = (0,)*g
    for j, (K, L) in enumerate(records, 1):
        check(len(K) == len(L) == g and (j > 1 or all(x == 1 for x in L)), "record")
        r = lift(a, [residue*L[i]-K[i]-a[i]*values[i] for i in range(g)])
        w = lift(a, [step*L[i]-a[i]*changes[i] for i in range(g)])
        d = gcd(den, w[0])
        check(r[0] % d == 0, "inconsistent carries")
        factor = den//d
        start = (-r[0]//d)*pow(w[0]//d, -1, factor) % factor
        residue += step*start
        step *= factor
        check(0 <= residue < step and order**j <= step**g and step % part**j == 0, "spacing")
        check(all((r[i]+start*w[i]) % den == factor*w[i] % den == 0 for i in range(g)), "integrality")
        values = tuple((r[i]+start*w[i])//den for i in range(g))
        changes = tuple(v//d for v in w)
        yield residue, step


def identify(a, records, cap):
    """Use only integrality and the interval 2 <= b <= cap."""
    check(type(cap) is int and cap >= 2, "radix cap")
    for j, (residue, step) in enumerate(prefixes(a, records), 1):
        b = 2+(residue-2) % step
        check(b <= cap, "empty interval")
        if b+step > cap:
            return b, j, step
    return None


def trace(b, x, bits, first, last):
    """Read actual carries. Test the time seam and the repeated offsets."""
    check(type(b) is int and b >= 2 and 0 <= first < last <= len(x)//2 and x[0] and
          all(0 <= d < b for d in x), "input")
    starts, parts, a = groups(bits)
    initial = x
    low, high, z = [], [], []
    for bit in bits:
        c = bytearray([0])
        out = []
        for l, r in zip(x, reversed(x)):
            f, y = divmod(l+r+c[-1], b)
            c.append(f)
            out.append(y)
        check(c[-1] == int(bit), "growth")
        if c[-1]:
            out.append(1)
        x = tuple(reversed(out))
        low.append(c[:last+1])
        high.append(c[-1:-last-2:-1])
        if bit == "1":
            z.append(tuple(x[j]-high[-1][j] for j in range(last+1)))
    check(all(initial[j]+initial[-1-j] == x[j]+x[-1-j] for j in range(last)), "time seam")
    check(all(v[0] == 0 and v[first] == v[first+1] == v[last] for v in z), "growing offsets")
    rows = []
    for j in range(last):
        K, L = [], []
        for i, h in enumerate(starts):
            k, l = low[h][j]+high[h][j], low[h][j+1]-high[h][j]
            for t in parts[i]:
                k = 2*k+low[t][j]+high[t][j+1]
                l = 2*l+low[t][j+1]+high[t][j]
            t = (i+1) % len(a)
            l += high[starts[t]][j]
            check((j or l == 1) and 0 <= k <= 4*a[i]-2, "correction")
            check(z[t][j+1] == a[i]*(z[i][j+1]+z[i][j])+k-b*l, "column equation")
            K.append(k)
            L.append(l)
        rows.append((tuple(K), tuple(L)))
    return a, rows


def examples():
    def data(name):
        return json.loads((ROOT/"results"/(name+".json")).read_text())

    def eligible(bits):
        return 2*bits.count("1") < len(bits) and "11" not in bits*2

    def pad(bits):
        # More than enough inward layers for the 10^10 test even at order 3.
        return 22*bits.count("1")+2

    for b, family in catalogue().items():
        bits = family.schedule
        if eligible(bits):
            yield "one_run_catalog", b, bits, family.width, family.word(2*pad(bits))
    for name in ("single_seeds", "return_seeds", "nine_seeds"):
        for r in data(name)["entries"]:
            bits = r["schedule"]
            if eligible(bits):
                x = read_chunks(r["digits"])
                w = len(x)//2
                yield name, r["base"], bits, w, x[:w]+(r["inserted_digit"],)*(2*pad(bits))+x[w:]
    for case in data("paired_periods")["rows"]:
        b = case["base"]
        for cut in case["neutral"]:
            bits = cut["bits"]
            if not eligible(bits):
                continue
            for center in cut["centers"]:
                if "example" in center:
                    x, a, mid, y = center["example"]["phases"][0]
                    seed = tuple(int(c, b) for c in x+mid+y)
                    yield "paired_periods", b, bits, len(x), paired_seeds.insert(
                        seed, len(x), a, b, pad(bits))
    # Some of the same examples also occur in the short-cycle and six-step files.
    for name in ("paired_seeds", "six_examples", "eight_examples"):
        if name == "paired_seeds":
            rows = data(name)["entries"]
            with lzma.open(paired_seeds.DIGITS, "rt") as inp:
                pairs = [(r, line) for r, line in zip(rows, inp, strict=True) if eligible(r["schedule"])]
        else:
            rows = data(name)
            if isinstance(rows, dict):
                rows = rows["entries"]
            lines = (ROOT/"results"/(name+".txt")).read_text().splitlines()
            pairs = [(r, line) for r, line in zip(rows, lines, strict=True) if eligible(r["schedule"])]
        for r, line in pairs:
            x = tuple(map(int, line.split(",")))
            b, bits = r["base"], r["schedule"]
            if "carries" in r:
                w = r["width"]
                x = paired_seeds.insert(x, w, (b-1)*int(r["carries"][-1]), b, pad(bits))
            else:
                w = len(x)//2
                x = x[:w]+(r["inserted_digit"],)*(2*pad(bits))+x[w:]
            yield name, b, bits, w, x


def verify():
    results, seen = [], set()
    for source, b, bits, w, word in examples():
        check(2 <= b <= CAP, "range")
        g = bits.count("1")
        a, rows = trace(b, word, bits, w, max(w+1, 22*g))
        den, order, part = parameters(a)
        k = (b, bits, w, tuple(rows[:w+1]))
        if k in seen:
            continue
        seen.add(k)
        answer, u, v = equation(a, rows[:w+1], w)
        check(answer == b, "loop inversion")
        radix, depth, step = identify(a, rows, CAP)
        check(radix == b and depth <= 22*g, "prefix")
        n = max(depth, w+1)
        code = json.dumps(rows[:n], separators=(",", ":")).encode()
        item = dict(source=source, base=b, bits=bits, first=w, repeat=w+1, denominator=den,
                    order=order, part=part, depth=depth, modulus=step, coefficient_bits=max(
                        abs(x).bit_length() for x in u), carry_sha256=sha256(code).hexdigest())
        if b == 13:
            item.update(records=rows[:depth], progression=list(prefixes(a, rows[:depth])))
        results.append(item)
    lengths = Counter(r["depth"] for r in results)
    return dict(cap=CAP, records=len(results), bases=len(set(r["base"] for r in results)),
                schedules=len(set(r["bits"] for r in results)), maximum=max(lengths),
                depths={str(k): lengths[k] for k in sorted(lengths)}, examples=results)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = verify()
    store(REPORT, data, args.write)
    print("Recovered", data["records"], "records in", data["bases"], "bases")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof = proof_replay.verify(Path(tmp), MODULES, KEYS)
            inputs = [Path("formal")/(name+".lean") for name in MODULES]
            proof["inputs"] = {str(path): sha256((ROOT/path).read_bytes()).hexdigest() for path in inputs}
            store(LEAN, proof, args.write)


if __name__ == "__main__":
    main()
