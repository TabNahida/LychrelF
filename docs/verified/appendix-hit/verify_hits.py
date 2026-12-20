#!/usr/bin/env python3
"""Check the C++ enumeration against counts derived independently in Python."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "check_hits.cpp"
LIMIT = 1_100_000


def reverse(n, b):
    ans = 0
    while n:
        n, rem = divmod(n, b)
        ans = b * ans + rem
    return ans


def counts(b, k, start, end):
    if b == 2:
        result = [0, 0]
        for n in range(start, end):
            digits = format(n, "b")
            x = n + int(digits[::-1], 2)
            ds = format(x, "b")
            if ds == ds[::-1]:
                result[x >= end] += 1
        return result
    if k == 1:
        return [(b - 1) // 2, b % 2]
    m, odd = divmod(k, 2)
    a = (b*(b-1)//2) * (b*(b+1)//2)**(m-1) * ((b+1)//2)**odd
    c = (b-2) * (b-1)**(m-1) * (1+b%2)**odd
    return [a, c]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--compiler", default="g++")
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--write", action="store_true")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "check_hits"
        flags = ["-fsanitize=undefined", "-fno-sanitize-recover=all"] if a.sanitize else []
        subprocess.run([a.compiler, "-std=c++20", "-O3", "-Wall", "-Wextra", "-Werror",
                        *flags, SRC, "-o", exe], check=True)
        actual = subprocess.check_output([exe])
    rows = []
    direct = 0
    for b in range(2, 65):
        start, k = 1, 1
        while start*b <= LIMIT:
            end = start*b
            same, grows = counts(b, k, start, end)
            rows.append([b, k, end-start, same, grows])
            if b == 2:
                direct += end-start
            else:
                # Verify the column test on selected individual inputs at each width.
                for n in sorted(set(range(start, min(start+512, end))) |
                                set(range(max(start, end-512), end))):
                    d, u = [], n
                    while u:
                        u, r = divmod(u, b)
                        d.append(r)
                    q = [x+y for x, y in zip(d, reversed(d))]
                    x = n + reverse(n, b)
                    pal = x == reverse(x, b)
                    if (max(q) < b, set(q) <= {0, b+1}) != (pal and x < end, pal and x >= end):
                        raise ValueError((b, n))
                    direct += 1
            start, k = end, k+1
    want = "".join(",".join(map(str, row))+"\n" for row in rows).encode()
    if actual != want:
        raise ValueError("width counts differ")
    report = dict(inputs={f.name: sha256(f.read_bytes()).hexdigest() for f in (SRC, Path(__file__))},
                  enumeration_sha256=sha256(want).hexdigest(), python_direct=direct, limit=LIMIT,
                  tested=sum(row[2] for row in rows), columns=["base", "width", "inputs",
                                                            "same_width_hits", "growing_hits"], rows=rows)
    raw = (json.dumps(report, indent=2, sort_keys=True)+"\n").encode()
    path = ROOT / "hits.json"
    if a.write:
        path.write_bytes(raw)
    if raw != path.read_bytes():
        raise ValueError("saved counts differ")
    print("Verified", report["tested"], "positive inputs in", len(rows),
          "complete widths across bases 2 through 64 and", direct, "direct Python checks")


if __name__ == "__main__":
    main()
