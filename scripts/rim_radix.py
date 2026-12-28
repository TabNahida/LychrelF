"""Recover an alternating return's radix from carry counts with no digit labels."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import broad_centers, paired_seeds, proof_replay, triple197  # noqa: E402
from scripts.return_seeds import check, insert, read_chunks, step, store  # noqa: E402

MODULES = ("RimGroup", "RimStart", "RimScore", "RimFlux", "RimRadix",
           "RimDrift", "RimPrecision", "RimCounts",
           "RimNeighbors", "RimRay", "RimTwin")
KEYS = ["Rim.Panel."+name for name in (
    "identify", "readLoop", "short", "same", "read", "fits", "grow", "lowerScale",
    "recover", "ceiling", "identity", "unequal", "total", "radial", "localStep",
    "extreme", "scale", "penalty", "initial", "second", "first", "firstSum",
)] + ["Rim.Group.transport", "Rim.Group.split", "Rim.large", "Rim.unique",
      "Rim.Near.bands", "Rim.Near.path", "Rim.Near.indistinguishable"]
LEAN = ROOT/"results/rim_radix_lean.json"
REPORT = ROOT/"results/rim_radix.json"


def evaluate(digits, n):
    """Evaluate a signed base -2 expansion, high coefficient first."""
    def part(i, k):
        if k <= 64:
            a = 0
            for d in digits[i:i+k]:
                a = -2*a+d
            return a
        r = (k//2) & ~1
        return (part(i, k-r) << r) + part(i+k-r, r)
    return part(0, n)


def symbols(rows):
    for j, (c, r, _, f) in enumerate(rows[:-1]):
        d, _, e, _ = rows[j+1]
        yield c-r+f-e, d+r+2*e-f


def candidates(g, score, coeff):
    """Return the inclusive radix interval from one pair (F,K), None for no upper limit."""
    lo, hi = 4, None
    # In terms of n=b-1 these are n*K >= 3*F-2*g and n*(K-g) <= 3*F+2*g.
    for a, d in ((coeff, 3*score-2*g), (g-coeff, -3*score-2*g)):
        if a > 0:
            lo = max(lo, -((-d)//a))
        elif a < 0:
            hi = d//a if hi is None else min(hi, d//a)
        else:
            check(d <= 0, "impossible constant bound")
    check(hi is None or lo <= hi, "no compatible radix")
    return lo+1, None if hi is None else hi+1


def identify(g, pairs):
    """Stop at the first single-layer bound that isolates one integer."""
    score = coeff = 0
    for j, (v, a) in enumerate(pairs, 1):
        score = -2*score+v
        coeff = -2*coeff+a
        lo, hi = candidates(g, score, coeff)
        if lo == hi:
            return lo, j
    return None


def neighbors(k):
    """Construct two actual starts in adjacent bases with 2*k-1 shared layers."""
    check(k >= 6, "exponent")
    depth = 2*k-1
    result = []
    for b in (2**k-2, 2**k-1):
        mod = 2*b+7
        low, high = [], []
        z = c = r = 0
        ell = 3
        for j in range(depth):
            ell = mod*(1+r)-2*ell
            h = int(2*ell > mod)
            q = b-2 if j == 0 else b*(1+r)-2+r-z-h
            high.append(z+1-r)
            low.append(q-high[-1])
            c, r = r, h
            z = (ell-5-2*r+c)//2
        x = tuple(high + ([1, b-1] if r else [0, b-2]) + low[::-1])
        y = step(b, x)
        w = step(b, y)
        check((len(x), len(y), len(w)) == (4*k, 4*k, 4*k+1), "central lengths")
        check(x[:depth] == w[:depth] and x[-depth:] == w[-depth:], "two-step return")
        check(all(v[0] != v[-1] for v in (x, y, w)), "outer mismatch")
        result.append((b, x, record(b, x, 1, None, depth)))
    left, right = (r for _, _, r in result)
    check(left[:-1] == right[:-1] and left[-1][::2] == right[-1][::2], "different carry counts")
    check(identify(1, symbols(left)) is None, "premature identification")
    return result


def equation(rows, first):
    """Four counts (ordinary low/high, overflow low/high) per radial cut."""
    last = len(rows)-1
    check(0 <= first < last, "cut indices")
    g = rows[0][3]
    check(g > 0 and rows[0] == (0, 0, 0, g), "outer carries")
    check(all(len(v) == 4 and all(isinstance(x, int) and 0 <= x <= g for x in v)
              for v in rows), "carry counts")
    check(rows[first][:3] == rows[last][:3], "unequal stored bits")
    changes, coeffs = zip(*symbols(rows))

    def difference(v):
        return evaluate(v, last) - evaluate(v, first)
    return 3*difference(changes), difference(coeffs)


def recover(rows, first):
    """Necessary arithmetic test. Admissibility of the record is a separate check."""
    u, v = equation(rows, first)
    check(u and v and u % v == 0 and u//v >= 4, "no exact radix")
    return 1 + u//v


def record(b, x, g, first, last):
    """Read carries directly from ordinary additions. Test full cut equality too."""
    check(b >= 5 and g >= 1 and (first is None or 0 <= first < last) and 2*last <= len(x) and x[0] and
          all(0 <= d < b for d in x), "input")
    initial = x
    sides = []
    for j in range(2*g):
        size = len(x)
        out, carries = [], bytearray([0])
        for a, d in zip(x, reversed(x)):
            carry, e = divmod(a+d+carries[-1], b)
            carries.append(carry)
            out.append(e)
        check(carries[-1] == j%2, "nonalternating schedule")
        if carries[-1]:
            out.append(1)
        x = tuple(reversed(out))
        low = carries[:last+1]
        high = carries[-1:-last-2:-1]
        if first is not None:
            check(low[first] == low[last], "low carries")
            if j%2:
                check(x[first]-high[first] == x[last]-high[last], "high offset")
            else:
                check(high[first] == high[last], "ordinary high carries")
        sides.extend((low, high))
    check(all(initial[j]+initial[-1-j] == x[j]+x[-1-j] for j in range(last)),
          "time seam")
    counts = [tuple(map(sum, zip(*sides[i::4]))) for i in range(4)]
    return list(zip(*counts))


def literals():
    def read(name):
        return json.loads((ROOT/"results"/(name+".json")).read_text())
    for name in ("paired_seeds", "short_cycles", "center_powers", "deep_centers",
                 "center_branches", "broad_centers"):
        if name == "paired_seeds":
            seeds = paired_seeds.read()
        elif name == "broad_centers":
            seeds = broad_centers.read()
        else:
            seeds = [tuple(map(int, row.split(",")))
                     for row in (ROOT/"results"/(name+".txt")).read_text().splitlines()]
        for r, x in zip(read(name)["entries"], seeds, strict=True):
            if r["period"] != 2*r["growth"]:
                continue
            b, w, g = r["base"], r["width"], r["growth"]
            a = (b-1)*int(r["carries"][-1])
            yield name, b, paired_seeds.insert(x, w, a, b, 2), g, w, 1
    for r in read("period_four_census")["witnesses"]:
        if r["schedule"] == "0101":
            w = r["width"]
            yield "period_four_census", r["base"], insert(tuple(r["seed"]), w, r["digit"], 4), 2, w, 1
    for r in read("return_seeds")["entries"]:
        if r["base"] == 426:
            x = read_chunks(r["digits"])
            w = len(x)//2
            yield "return_seeds", 426, insert(x, w, r["inserted_digit"], 4), 4, w, 1
    for seed in triple197.read():
        x, u, y = triple197.certify(seed)[3]
        yield "triple197", 197, x+u*8+y, 3, len(x), 3


def verify():
    rows = []
    for source, b, x, g, w, h in literals():
        r = record(b, x, g, w, w+h)
        check(b == recover(r, w), "radix")
        u, v = equation(r, w)
        check(abs(u) <= 3*g*(2**(w-1)+2**(w+h-1)-2), "ceiling")
        item = dict(source=source, base=b, growth=g, first=w, last=w+h,
                    counts_sha256=sha256(bytes(y for row in r for y in row)).hexdigest(),
                    numerator_bits=u.bit_length(), denominator_bits=v.bit_length())
        # The repeated cut lets us reuse its finite cycle as often as necessary.
        depth = 2+(b*b-1).bit_length()
        v = list(symbols(r[:depth+1]))
        if depth > w+h:
            v.extend((v[w:]*depth)[:depth-w-h])
        found, steps = identify(g, v)
        check(found == b and steps <= depth, "prefix recovery")
        item.update(prefix=steps, bound=depth)
        if b == 26:
            item.update(counts=r, numerator=u, denominator=v)
        rows.append(item)
    checks = []
    for k in (*range(6, 130), 256, 512, 1024):
        left, right = neighbors(k)
        item = dict(exponent=k, pairs=2*k-1)
        if k == 7:
            item["words"] = {str(b): x for b, x, _ in (left, right)}
        checks.append(item)
    return dict(records=len(rows), bases=len({r["base"] for r in rows}),
                by_source=dict(Counter(r["source"] for r in rows)),
                pairs=sum(r["last"]*r["growth"]*2 for r in rows), examples=rows,
                adjacent_bases=checks)


def extension(million=False):
    """Check the new two-digit growth cases using just a prefix of the table."""
    from scripts import four_survey
    region = four_survey.MILLION if million else four_survey.EXTENSION
    data = json.loads(region.report.read_text())
    four_survey.verify(data, region)
    results = []
    for r, x in four_survey.read(data["entries"], path=region.residues):
        if r["growth"] != 2:
            continue
        b = r["base"]
        d = 2+(b*b-1).bit_length()
        check(d < r["width"], "prefix reaches the middle")
        rows = record(b, x, 2, None, d)
        v = list(symbols(rows))
        actual, depth = identify(2, v)
        check(actual == b, "prefix mismatch")
        score, coeff = 0, 0
        for change, inc in v[:depth]:
            score, coeff = change-2*score, inc-2*coeff
        entry = dict(base=b, depth=depth, bound=d, score=score, coefficient=coeff)
        if b == (960739 if million else 497201):
            entry["counts"] = rows[:depth+1]
        results.append(entry)
    check(len(results) == (173 if million else 123), "coverage")
    return dict(count=len(results), max_depth=max(r["depth"] for r in results),
                examples=results)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    interval = ap.add_mutually_exclusive_group()
    interval.add_argument("--extension", action="store_true",
                          help="use the four-step extension to base 500001")
    interval.add_argument("--million", action="store_true",
                          help="use the four-step census from base 500002 to 1000001")
    args = ap.parse_args()
    if args.extension or args.million:
        data = extension(args.million)
        path = "rim_million.json" if args.million else "rim_extension.json"
        store(ROOT/"results"/path, data, args.write)
        print("Recovered", data["count"], "bases from up to", data["max_depth"], "layers")
    else:
        data = verify()
        store(REPORT, data, args.write)
        print("Recovered", data["records"], "records in", data["bases"], "bases")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)


if __name__ == "__main__":
    main()
