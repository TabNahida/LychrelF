#!/usr/bin/env python3
"""Compare direct C++ columns, Python integer reversal and the proved window."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LIMIT = 1 << 20
REPORT = ROOT / "target_scan.json"


def check(test, issue):
    if not test:
        raise ValueError(issue)


def schedule(b):
    """Return a test limit, the predicted first time (zero if absent), and a label."""
    m = b.bit_length()-1
    u = 1 << m
    if u == b:
        return m+7, 0, "power"
    if 4*u+2 <= 3*b and 2*b <= 3*u:
        return m+7, m+3, "early"
    if u == 4 and b == 5:
        return m+7, m+5, "five"
    if 5*b == 8*u+3:
        return m+7, m+6, "six"
    if u == 8 and b == 10:
        return m+7, m+7, "decimal"
    if 9*b == 16*u+5:
        return m+7, m+7, "line"
    if u+3 <= b and 48*u+26 <= 43*b and 8*b <= 9*u+4:
        return m+7, m+7, "late"
    return m+7, 0, "clear"


def replay(b, stop):
    n = b**6 + (b-1)*(b**4+b**2) + (b-2)*b**3
    for t in range(stop+1):
        x, r = n, 0
        while x:
            x, d = divmod(x, b)
            r = r*b+d
        if n == r or t == stop:
            check(t > 0, "palindromic input")
            return t if n == r else 0, n
        n += r


def from_digits(b, ds):
    check(ds and ds[0] and all(0 <= d < b for d in ds), "noncanonical digits")
    n = 0
    for d in ds:
        n = n*b+d
    return n


def test(b, row=None):
    stop, expected, label = schedule(b)
    hit, final = replay(b, stop)
    check(hit == expected, f"formula at {b}")
    if row is not None:
        base, native, width, *ds = map(int, row.split())
        check(base == b and native == hit and len(ds) == width and from_digits(b, ds) == final,
              f"native digits at {b}")
    if label == "early":
        u = 1 << (stop-7)
        h, y = 2*u-b, 2*b-2*u-1
        half = [h+1, 2*h+1, b-2, 3*y-b]
        check(from_digits(b, half + half[::-1]) == final, "first palindrome digits")
    if b == 10:
        check(hit == 10 and final == 4964444694, "decimal")
    return label


def boundaries():
    more = set()
    for m in (21, 22, 28, 30, 31, 32, 63, 64, 100, 127, 128, 257, 521):
        u = 1 << m
        for cut in (u, 2*u, (4*u+2)//3, 3*u//2, (8*u+3)//5, (16*u+5)//9,
                    (48*u+26)//43, (9*u+4)//8):
            for dx in range(-2, 3):
                more.add(cut+dx)
    return more


def run(compiler, sanitize):
    flags = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror", "-Wpedantic"]
    if sanitize:
        flags += ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
    hist = Counter()
    even = Counter()
    by_power = {}
    digest = sha256()
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp)/"plan"
        scan = Path(tmp)/"scan"
        subprocess.run([compiler, *flags, ROOT/"offset_plan.cpp", "-o", program], check=True)
        subprocess.run([compiler, *flags, ROOT/"target_scan.cpp", "-o", scan], check=True)
        check(subprocess.check_output([program]) == (ROOT/"OffsetPlan.lean").read_bytes(),
              "C++ generator differs")
        with tempfile.TemporaryFile(dir=tmp) as f:
            subprocess.run([scan], stdout=f, check=True)
            f.seek(0)
            for b in range(2, LIMIT+1):
                line = next(f)
                digest.update(line)
                label = test(b, line)
                hist[label] += 1
                if b % 2 == 0:
                    even[label] += 1
                if b & (b-1) == 0:
                    n = b.bit_length()-1
                    check(hist["early"] == b//6, "dyadic early count")
                    check(hist["six"] == (n+1)//4, "offset six count")
                    check(hist["line"] == (n+1)//6, "offset seven line count")
                    by_power[n] = dict(hist)
                    if n >= 16:
                        print("Checked all targets through", b, flush=True)
            check(next(f, None) is None, "trailing base")
    extra = boundaries()
    for b in sorted(extra):
        test(b)
    return dict(first=2, last=LIMIT, count=LIMIT-1, cumulative_by_exponent=by_power,
                histogram=dict(hist), even_bases=dict(even), additional_boundaries=len(extra),
                largest_extra=str(max(extra)), native_output_sha256=digest.hexdigest(),
                scope="A_b only, up to floor(log2 b)+7. Clear means no hit within that window.",
                inputs={file: sha256((ROOT/file).read_bytes()).hexdigest() for file in (
                    "offset_plan.cpp", "OffsetPlan.lean", "target_scan.cpp", "verify_target.py")})


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--compiler", default="g++")
    p.add_argument("--ubsan", action="store_true")
    args = p.parse_args()
    data = run(args.compiler, args.ubsan)
    raw = (json.dumps(data, indent=2, sort_keys=True)+"\n").encode()
    if args.write:
        REPORT.write_bytes(raw)
    check(REPORT.read_bytes() == raw, "target audit differs")
    print("Verified", data["count"], "targets and", data["additional_boundaries"],
          "larger boundary cases with independent integers")


if __name__ == "__main__":
    main()
