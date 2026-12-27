"""Recover the base and input of short reverse-and-add shifts from carry records."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import one_shift, proof_replay  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT / "results/carry_records.json"
LIST = ROOT / "results/carry_records.txt"
LEAN = ROOT / "results/carry_records_lean.json"
MODULES = (*one_shift.MODULES, "RecoverColumns", "RecoverFraction", "RecoverUnique", "RecoverBound",
           "SmallShift", "FiveFamily", "FiveColumns", "FiveBalance", "FiveMaximum",
           "VisitDigits", "VisitChain", "VisitLimit", "FiveTimes", "SixColumns", "SixNormal",
           "SixZero", "ShiftRigidity", "ShiftMersenne", "SixMinimum",
           "LongShift", "SevenShift", "ShiftWidths")
KEYS = ["RecoverBase.outer", "RecoverBase.recurrence", "RecoverBase.term",
        "RecoverBase.fraction", "RecoverBase.unit", "RecoverBase.nonzero",
        "RecoverBase.recover", "RecoverBase.sameInput", "RecoverBase.injective",
        "RecoverBase.control", "RecoverBase.backward", "RecoverBase.height",
        "SmallShift.minimum", "SmallShift.attain", "SmallShift.equations",
        "SmallShift.Five.parameters", "SmallShift.stepTwo", "SmallShift.sharpTwo",
        "SmallShift.ceiling", "SmallShift.sharpFive", "SmallShift.times",
        "SmallShift.immediate", "SmallShift.sixEquations", "SmallShift.Six.uniform",
        "SmallShift.Six.forced", "SmallShift.atLeastSix", "SmallShift.extremal",
        "SmallShift.Long.shiftOne", "SmallShift.Long.wind", "SmallShift.Long.result",
        "SmallShift.Seven.wind", "SmallShift.Seven.result", "SmallShift.shape",
        "SmallShift.wide", "SmallShift.minimumNonzero"]
JOBS = tuple((p, d) for p in range(2, 15) for d in range(2, 3+56//p))


def weights(d, m):
    """Symmetric test vector for the internal columns."""
    i = (d-1)//2
    v = [0]*d
    if d % 2:
        v[i] = 2*m**i
        v[i-1] = v[i+1] = m**(i-1)
        i -= 1
    else:
        v[i] = v[i+1] = m**i
    while i:
        check(v[i] % m == 0, "integrality")
        v[i-1] = v[d-i] = v[i]//m-v[i+1]
        i -= 1
    return v


def fraction(p, codes):
    """No base or input digits required. Include the final bit in each code."""
    d, m = len(codes), 1 << (p-1)
    check(p >= 2 and d and codes[0] == codes[-1] == 1, "exterior bits")
    check(all(0 <= c < 2*m for c in codes), "carry range")
    if d == 1:
        return 2*m, 1
    w = [m*(x & 1)+(y >> 1) for x, y in zip(codes, list(codes[1:])+[0])]
    h, k = [1], [0]
    for i in range((d+1)//2):
        j = d-1-i
        u = (w[i-1] if i else 0)+(w[j-1] if j else 0)
        v = w[i]+w[j]
        h.append(h[i]-(m*m*h[i-1] if i else 0)+m**i*u)
        k.append(k[i]-(m*m*k[i-1] if i else 0)+m**i*v)
    step = 1+d % 2
    n, t = k[-1]-m**step*k[-1-step], h[-1]-m**step*h[-1-step]
    lam = weights(d, m)
    top = sum(x*y for x, y in zip(lam, w))
    bottom = lam[0]-m*lam[1]+sum(x*y for x, y in zip(lam[1:], w))
    check(t % m == 1 and (n, t) == (top, bottom), "inconsistent carry fraction")
    check(abs(n) <= 4*d*m**((d+1)//2), "maximum size")
    return n, t


def replay(p, b, digits):
    """Use ordinary integers for the orbit, deriving carries from modular suffixes."""
    d = len(digits)
    check(b >= 2 and digits[0] == 1 and all(0 <= t < b for t in digits), "digits")
    x = 0
    for t in digits:
        x = b*x+t
    powers = [b**j for j in range(d, 0, -1)]
    y, mask, visits = x, [0]*d, []
    for j in range(p):
        a, z = y, 0
        while a:
            a, t = divmod(a, b)
            z = b*z+t
        if z == y:
            visits.append(j)
        for i, k in enumerate(powers):
            mask[i] = 2*mask[i]+int((y % k)+(z % k) >= k)
        y += z
        check((y >= powers[0]) == (j+1 == p), "overflow time")
    check(y == b*x, "shift")
    n, t = fraction(p, mask)
    check(b*t == n and b % (1 << (p-1)) == (mask[1] >> 1 if d > 1 else 0), "radix")
    return mask, visits


def avoiding(p, d):
    """Shortest shift with nonzero units, and a witness at every greater width."""
    check(p >= 2 and d >= 7, "delay and width")
    m = 1 << (p-1)
    q = 3*m
    b = m*q+q//2-1
    if d == 7:
        return b, [1, 0, q-1, b-2*q, 2*q-2, b-2*q, q]
    return b, [1, 1, q-1, b-q-1]+[b-1]*(d-8)+[b-2, b-2, b-q, q]


def read(text, audit=False, jobs=JOBS):
    rows, work = {}, []
    for line in text.splitlines():
        tag, *fields = line.split()
        p, d, *rest = map(int, fields)
        check(len(work) < len(jobs) and (p, d) == jobs[len(work)], "job order")
        if tag == "W":
            b, *word = rest
            check(len(word) == d, "job width")
            rows.setdefault((p, d), []).append((b, *word))
        else:
            check(tag == "Z" and len(rest) == 3-int(audit), "summary")
            check(rest[0] >= rest[1] >= rest[-1] > 0, "counts")
            values = rows[p, d]
            check(len(values) == len(set(values)) == rest[-1], "hit count")
            work.append([p, d, *rest[:-1]])
            values.sort()
    check(len(work) == len(jobs), "missing jobs")
    return rows, work


def compare(one, two, jobs=JOBS):
    first, work = read(one, jobs=jobs)
    second, audit = read(two, audit=True, jobs=jobs)
    check(first == second, "independent enumerations differ")
    return first, [a+[b[2]] for a, b in zip(work, audit)]


def search(native):
    data = "".join(f"{p} {d}\n" for p, d in JOBS)

    def run(name):
        return subprocess.run([native/name], input=data, text=True, check=True,
                              stdout=subprocess.PIPE).stdout

    with ThreadPoolExecutor(max_workers=2) as pool:
        return compare(*pool.map(run, ("carry_records", "audit_carry_records")))


def restore(text):
    rows = {}
    for p, d in JOBS:
        values = []
        for k in range(1 << ((d-1)//2)):
            half = [1]+[(k >> i) & 1 for i in range((d-1)//2)]
            values.append((1 << p, *half, *reversed(half[:d//2])))
        rows[p, d] = values
    for line in text.splitlines():
        p, b, *word = map(int, line.split())
        check(b != 1 << p, "palindromic entry")
        rows[p, len(word)].append((b, *word))
    for values in rows.values():
        values.sort()
    return rows


def verify(rows, work, jobs=JOBS):
    listing, complete, bases, by_delay = [], sha256(), set(), {}
    total = pal = visits = 0
    check(set(rows) == set(jobs) and len(work) == len(jobs), "shape")
    for (p, d), (q, w, outer, integral, inner) in zip(jobs, work):
        check((p, d) == (q, w), "work order")
        values = rows[p, d]
        check(values == sorted(set(values)), "order")
        check(inner >= outer >= integral >= len(values), "search counts")
        seen, special = set(), 0
        r = by_delay.setdefault(p, [p, 0, 0, 0, 0])
        r[1] = max(r[1], d)
        for b, *digits in values:
            check(len(digits) == d, "width")
            mask, times = replay(p, b, digits)
            code = tuple(mask)
            check(code not in seen, "duplicate carry record")
            seen.add(code)
            line = " ".join(map(str, (p, b, *digits)))+"\n"
            complete.update(line.encode())
            total += 1
            if b == 1 << p:
                check(times == list(range(p)) and max(digits) == 1, "palindrome")
                special += 1
                continue
            check(0 not in times and d >= 5, "minimum width")
            if d == 5:
                m = 1 << (p-1)
                cap = 29 if p == 3 else m*m+m//2-1
                check(p >= 3 and b <= cap and 1 in times, "five-digit bound")
                check(times == [i for i in range(1, p) if not b & (m >> i)], "visit bits")
            if d == 6:
                check((not times) == (b+1 == 1 << p and digits == [1, 0, b-1, b-2, b-1, 0]),
                      "six-digit classification")
            listing.append(line)
            bases.add(b)
            visits += bool(times)
            r[2] += 1
            r[3] += bool(times)
            r[4] = max(r[4], b)
        check(special == 1 << ((d-1)//2), "palindrome count")
        pal += special
    for p, d in jobs:
        if d >= 7:
            b, word = avoiding(p, d)
            check((b, *word) in rows[p, d], "absent nonzero-unit construction")
    report = {
        "work_columns": ["p", "width", "outside_in", "integral_at_least_m", "inside_out"],
        "work": work,
        "delay_columns": ["p", "max_width", "nonpalindromes", "with_visits", "max_nonpal_base"],
        "by_delay": list(by_delay.values()),
        "shifts": total, "palindromes": pal, "nonpalindromes": len(listing),
        "nonpal_bases": len(bases), "with_visits": visits,
        "all_words_sha256": complete.hexdigest(),
    }
    return report, "".join(listing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true")
    parser.add_argument("--native", type=Path, default=ROOT/"build/native")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.search:
        parser.error("--write requires --search")
    if args.search:
        rows, work = search(args.native)
    else:
        rows, work = restore(LIST.read_text()), json.loads(REPORT.read_text())["work"]
    report, words = verify(rows, work)
    store(REPORT, report, args.write)
    if args.write:
        LIST.write_text(words)
    else:
        check(words == LIST.read_text(), "word list changed")
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, proof_replay.verify(Path(tmp), MODULES, KEYS), args.write)
    print(f"{len(work)} jobs, {report['shifts']} shifts, {report['nonpalindromes']} "
          f"nonpalindromes in {report['nonpal_bases']} bases")


if __name__ == "__main__":
    main()
