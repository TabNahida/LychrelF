#!/usr/bin/env python3
"""Cross-check arbitrary-radix halving against inverse carries, roots and ordinary integers."""
import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402
from scripts import verify_short_ancestors as inverse  # noqa: E402
from scripts import verify_power_ancestors as arithmetic  # noqa: E402
from scripts import verify_entrance_times as timing  # noqa: E402

REPORT = ROOT/"results/five_chains.json"
LIMIT = 4096
SMALL = sorted(set(range(2, LIMIT+1)) | set(inverse.BASES))
DELAYED = {(2*h-1)*(8*h*h+1): k for k in (24, 32, 48, 64, 100) for h in [2**k]}
LARGE = sorted({2**k+j for j in (-1, 0, 1) for k in (64, 80, 127)} | set(DELAYED)
               | {10**80, 10**100+1, 10**100-1, 2**521-1})


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def roots(b):
    """Actual center here. The three/four alternatives are independent of carry enumeration."""
    d = b//2
    yield (b-1, b-1, b-1), 2
    if b % 2 == 0:
        return
    for (_, x, y, z), depth in inverse.six_rows(b).items():
        if x == b:
            continue
        if y == 2*d:
            for v, w in ((2*d-x, d), (2*d-x, 2*d), (4*d-x, 2*d)):
                yield (2*d+x, v, w), depth+1
        if 2*x <= d and ((y, z) == (2*x, 3*x) or ((y, z) == (3*x, 5*x) and x % 2 == 0)):
            for v in (y-x, y-x+2*d):
                for w in ((z-y+x)//2, (z-y+x)//2+d):
                    yield (2*d+x, v, w), depth+1


def chains(b):
    result = {}
    radix = 2*b*b-1
    for (x, y, z), depth in roots(b):
        r = radix*x+b*y+z
        length = min(x.bit_length(), inverse.valuation(r)+1)
        for i in range(length):
            a, low = divmod(r >> i, radix)
            c, e = divmod(low, b)
            check(a == x >> i and c <= 2*b-2, "invalid halving")
            key = (5, a, c, 2*e)
            check(key not in result, "collision in root formula")
            result[key] = depth+i
    if b > 2 and (b+1) & b == 0:
        check(len(result) == 7*(b.bit_length()-1), "Mersenne chain count")
    if b > 3 and (b-1) & (b-2) == 0:
        k = b.bit_length()-1
        check(len(result) == 4*k*(k-1)+7, "successor chain count")
    return result


def stats(b, items, target=False):
    least = arithmetic.goal(b) if target else 0
    count = clear = strict = int(target)
    for key, (_, first, mass, n) in items.items():
        count += mass
        if not first:
            clear += mass
            strict += mass-int(all(x % 2 == 0 for x in key[1:]))
        if not least or n < least:
            least = n
    return len(items)+int(target), count, least, clear, strict


def dyadic(k, sign):
    """(five classes, five inputs, all inputs, clear positive, clear strict) for b = 2^k +/- 1."""
    check(k >= 2 and sign in (-1, 1), "dyadic parameters")

    def exact(x, y):
        check(x % y == 0, "nonintegral evaluation")
        return x//y

    u = 2**k
    if sign == -1:
        rows = 7*(k-1)
        five = exact((39*k-47)*u*u+(12-36*k)*u+32*k+48, 16)
        mass = exact(80*u**3+(93*k-477)*u*u+(604-36*k)*u+48*k-144, 48)
        strict = exact(20*u**3+(21*k-125)*u*u+148*u-28, 12)
        clear = strict+k+1-int(k == 2)
    else:
        rows = 4*k*(k-1)+7
        five = exact((96*k-98)*u*u+(360*k-981)*u-288*k+2528, 18)
        mass = exact(477*u**3+(1536*k-788)*u*u+(5760*k-15264)*u-4608*k+38048, 288)
        clear = exact(97*u**3+344*u*u+624*u+512, 64)-48*int(k == 2)
        strict = clear-(5 if k == 2 else 10)
    return rows, five, mass, clear, strict


def clear_coefficient(b):
    if b % 2 == 0:
        return Fraction(1)
    if b % 4 == 1:
        return Fraction(97, 64)
    u = Fraction(1, 2**inverse.valuation(b+1))
    return Fraction(5, 3)-u/2-u*u/6


def parse(lines, b):
    check(next(lines, "") == f"B {b} 1", "wrong base header")
    rows = {}
    for line in lines:
        tag, *row = line.split()
        if tag != "H":
            break
        w, depth, x, y, z, hit, mass, least = map(int, row)
        key = w, x, y, z
        check(key not in rows and 3 <= w <= 6 and 0 <= hit < depth, "bad row")
        rows[key] = depth, hit, mass, least
    else:
        raise ValueError("missing totals")
    for w in range(3, 7):
        values = stats(b, {k: r for k, r in rows.items() if k[0] == w})
        check(line == f"W {w} "+" ".join(map(str, values)), "width totals")
        line = next(lines, "")
    total = stats(b, rows, target=True)
    check(line == "E "+" ".join(map(str, total)), "all totals")
    return rows


def audit(b, rows, comparison=None):
    """Every row is checked with the least actual integer and its ordinary one-step image."""
    expected = inverse.short_rows(b) | inverse.six_rows(b) | chains(b)
    check(expected == {key: dat[0] for key, dat in rows.items()}, f"root formula in {b}")
    times = {key: dat[:2] for key, dat in rows.items()}
    if comparison is not None:
        check(times == comparison, f"independent inverse carries in {b}")
    if b in DELAYED:
        timing.delays(DELAYED[b], times)
    goal = arithmetic.goal(b)
    widths = Counter()
    for key, (t, hit, mass, n) in rows.items():
        widths[key[0]] += mass
        bounds = inverse.split_bounds(b, key)
        check(inverse.mass(b, key) == mass, "mass")
        check(inverse.materialize(b, key, [lo for lo, _ in bounds]) == n, "minimum")
        nxt = n+arithmetic.number(b, arithmetic.digits(b, n)[::-1])
        ds = arithmetic.digits(b, nxt)
        if t == 1:
            check(nxt == goal and hit == 0, "terminal")
        else:
            sums = [ds[i]+ds[-1-i] for i in range((len(ds)+1)//2)]
            k = (len(ds), *sums, *([0]*(3-len(sums))))
            check(k in rows and rows[k][0]+1 == t, "broken path")
            inherited = rows[k][1]
            first = 1 if ds == ds[::-1] else inherited+1 if inherited else 0
            check(hit == first, "positive time")
    check(widths[5] <= 60*b*b*b.bit_length(), "five-digit bound")
    count, mass, least, clear, strict = stats(b, rows, target=True)
    for amount, c in ((mass, inverse.density(b)), (clear, clear_coefficient(b)),
                      (strict, clear_coefficient(b))):
        check(abs(amount-c*b**3) <= 128*b*b*b.bit_length(), "uniform asymptotic control")
    for sign in (-1, 1):
        u = b-sign
        if u >= 4 and u & (u-1) == 0:
            got = sum(key[0] == 5 for key in rows), widths[5], mass, clear, strict
            check(got == dyadic(u.bit_length()-1, sign), f"dyadic totals in base {b}")
    if b <= 9:
        literal = arithmetic.direct(b)
        test = sum(not timing.forward(b, n, t) for n, t in literal.items())
        test1 = sum(not any(timing.forward(b, n, t)) for n, t in literal.items())
        check((len(literal), min(literal), test1, test) == (mass, least, clear, strict), "literal set")
    return dict(base=b, classes=count, members=mass, least=least, clear_positive=clear,
                clear_strict=strict, five_classes=sum(k[0] == 5 for k in rows),
                five_inputs=widths[5], max_first=max(dat[1] for dat in rows.values()),
                max_depth=max(dat[0] for dat in rows.values()))


def reference(lines, b):
    check(next(lines, "") == f"B {b} {b} 2", "carry header")
    rows = {}
    for line in lines:
        tag, *values = line.split()
        if tag == "E":
            counts = Counter(k[0] for k in rows)
            check(list(map(int, values)) == [counts[w] for w in range(1, 7)], "carry totals")
            return rows
        base, w, t, x, y, z, hit = map(int, values)
        key = w, x, y, z
        check(base == b and tag == "H" and key not in rows, "carry row")
        rows[key] = t, hit
    raise ValueError("missing carry totals")


def queries(exe, examples):
    """Check point queries against the whole inverse set, including nonmembers."""
    size = 0
    for offset in range(0, len(examples), 8192):
        chunk = examples[offset:offset+8192]
        raw = "".join(f"{b} 2 {n}\n" for b, n, _ in chunk)
        result = subprocess.check_output([exe], input=raw, text=True)
        check(result == "".join(f"Q {b} {n} {t}\n" for b, n, t in chunk), "point query")
        size += len(chunk)
    return size


def points(b, rows):
    if b <= 9:
        direct = arithmetic.direct(b)
        for n in range(arithmetic.goal(b)+2):
            yield b, n, direct.get(n, -1)
        return
    goal = arithmetic.goal(b)
    yield b, goal, 0
    for n in (0, 1, goal-1, goal+1, b**7):
        yield b, n, -1
    for t, _, _, n in rows.values():
        yield b, n, t
        for nearby in (n-1, n+1):
            ds = arithmetic.digits(b, nearby)
            sums = [ds[i]+ds[-1-i] for i in range((len(ds)+1)//2)]
            key = len(ds), *sums, *([0]*(3-len(sums)))
            yield b, nearby, rows.get(key, (-1,))[0]


def run(bin_dir=None):
    rows_checked = bases_checked = 0
    query_count = 0
    examples = []
    native = sha256()
    with executable("five_chains", gmp=True, bin_dir=bin_dir) as exe, \
            executable("short_ancestors", bin_dir=bin_dir) as old:
        # Bound peak output even for the quadratic families.
        for bases, compare in ((SMALL, True), (LARGE, False)):
            chunk = 256 if compare else 1
            for i in range(0, len(bases), chunk):
                batch = bases[i:i+chunk]
                text = subprocess.check_output([exe], input="".join(f"{b} 1\n" for b in batch), text=True)
                native.update(text.encode())
                lines = iter(text.splitlines())
                if compare:
                    jobs = "".join(f"{b} {b} 2\n" for b in batch)
                    controls = iter(subprocess.check_output([old], input=jobs, text=True).splitlines())
                probe = []
                for b in batch:
                    rows = parse(lines, b)
                    audit_row = audit(b, rows, reference(controls, b) if compare else None)
                    probe.extend(points(b, rows))
                    if compare:
                        rows_checked += len(rows)
                        bases_checked += 1
                    if not compare or b <= 10 or b in (31, 63, 65, 129, 255, 257, 4095, 4097, 2**60):
                        examples.append(audit_row)
                query_count += queries(exe, probe)
                check(next(lines, None) is None, "extra classes")
                if compare:
                    check(next(controls, None) is None, "extra carry classes")
    sources = [Path(__file__).resolve(), ROOT/"scripts/five_chains.cpp", ROOT/"scripts/short_ancestors.cpp",
               ROOT/"scripts/verify_power_ancestors.py", ROOT/"scripts/verify_short_ancestors.py",
               ROOT/"scripts/verify_entrance_times.py", ROOT/"scripts/native.py"]
    return dict(through=LIMIT, carry_bases=bases_checked, carry_rows=rows_checked, extra=len(LARGE),
                point_queries=query_count, exhaustive_point_bases=list(range(2, 10)),
                examples=examples, native_sha256=native.hexdigest(),
                sources={f.name: sha256(f.read_bytes()).hexdigest() for f in sources},
                scope="Examples count A. Clearance stops at A. Carry comparisons exclude A.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    data = run(args.bin_dir)
    raw = json.dumps(data, sort_keys=True, indent=2)+"\n"
    if args.write:
        REPORT.write_text(raw)
    check(REPORT.read_text() == raw, "different halving report")
    print("Checked", data["carry_rows"], "rows by inverse carries and", data["extra"], "larger bases")


if __name__ == "__main__":
    main()
