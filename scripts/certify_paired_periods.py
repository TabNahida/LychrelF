#!/usr/bin/env python3
"""All-width tests for returns with two equally growing periodic words."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import paired  # noqa: E402

from scripts.native import executable  # noqa: E402

REPORT = ROOT / "results/paired_periods.json"
# Inclusive through these individual-addition periods, with no bound on
# the lengths of the finite ends or the finite center.
SCOPE = {3: 29, 4: 11, 5: 21, 6: 23, 7: 21, 8: 17, 9: 19,
         10: 23, 11: 17, 12: 13, 13: 19, 14: 15, 15: 21, 16: 13}
DIGITS = "0123456789ABCDEF"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()


def text(word):
    return "".join(DIGITS[d] for d in word)


def examples(b, bits, carries, odd, witness, exterior_depth, *, outer=None):
    """Give a complete arithmetic certificate, independently of the graph."""
    table = paired.example(b, bits, carries, odd, witness, outer=outer)
    g = bits.count("1")//2
    data = []
    for i, (x, mid, y, d) in enumerate(table):
        check(len(x) == len(y) == exterior_depth, "outer minimum")
        check(len(mid) == (len(witness)-1)*2 + odd + bits[:i].count("1"), "center width")
        check(x[0] and 2*d != b-1, "leading or neutral digit")
        for k in range(3):
            w = text(paired.materialize(b, table[i], k))
            z = text(paired.materialize(b, table[(i+1) % len(bits)],
                                        k + g*int(i+1 == len(bits))))
            check(int(w, b)+int(w[::-1], b) == int(z, b), "quadratic identity")
            check(len(z)-len(w) == int(bits[i]), "overflow")
        data.append([text(x), d, text(mid), text(y)])
    zero_ok = all(x+mid+y != (x+mid+y)[::-1] for x, mid, y, _ in table)
    return {"first_k": 0 if zero_ok else 1, "phases": data}


def exterior_rows(scope, output):
    rows, hits = [], []
    expected = [(b, p, g) for b, last in scope.items() for p in range(3, last+1)
                for g in range(2, (2*p//3 if b < 5 else p//2)+1, 2)
                if g*b.bit_length() >= p]
    for line in output.splitlines():
        tag, base, *tail = line.split()
        b = int(base)
        if tag == "N":
            bits, carries, w = tail
            check(len(bits) == len(carries) and not (set(bits+carries)-set("01")),
                  "bad boundary")
            check(expected[len(rows)] == (b, len(bits), bits.count("1")), "hit key")
            hits.append(dict(bits=bits, carries=carries, width=int(w)))
        else:
            p, g, n, v, e = map(int, tail)
            check(tag == "E" and expected[len(rows)] == (b, p, g), "outer key")
            keys = [(hit["bits"], hit["carries"]) for hit in hits]
            check(keys == sorted(set(keys)), "repeated or unordered boundaries")
            rows.append(dict(base=b, period=p, growth=g, schedules=n, vertices=v,
                             edges=e, neutral=hits))
            hits = []
    check(not hits and len(rows) == len(expected), "missing exterior data")
    return rows


def jobs(rows):
    for r in rows:
        for hit in r["neutral"]:
            for odd in (0, 1):
                full = int(r["base"] == 6 and r["period"] == 12)
                key = r["base"], hit["bits"], hit["carries"], odd, full
                yield "C " + " ".join(map(str, key)), hit


def path(line, tag, size, period):
    kind, *fields = line.split()
    check(kind == tag and len(fields) == 2*size*period, "path size")
    numbers = iter(map(int, fields))
    return [tuple((next(numbers), next(numbers)) for _ in range(period)) for _ in range(size)]


def centers(rows, output):
    lines = iter(output.splitlines())
    for key, hit in jobs(rows):
        fields = next(lines).split()
        check(fields[:6] == key.split(), "center key")
        b, bits, c, odd, full = int(fields[1]), fields[2], fields[3], int(fields[4]), bool(int(fields[5]))
        edges, useful_v, useful_e, *stages = map(int, fields[6:])
        check(stages and not len(stages) % 2 and stages[0] == 1, "layers")
        levels = stages[::2]
        caps = {j: n for j, n in enumerate(stages[1::2]) if n}
        item = dict(odd=odd, exhaust=full, levels=levels, caps=caps)
        if full or not caps:
            item.update(vertices=sum(levels), edges=edges)
        if full:
            item.update(useful_vertices=useful_v, useful_edges=useful_e)
        if caps:
            outer = [()] + path(next(lines), "O", hit["width"], len(bits))
            witness = path(next(lines), "P", min(caps)+1, len(bits))
            item["example"] = examples(b, bits, c, odd, witness, hit["width"], outer=outer)
        hit.setdefault("centers", []).append(item)
    check(next(lines, None) is None, "extra center data")


def solve(exe, scope):
    requests = "".join(f"E {b} {last}\n" for b, last in scope.items())
    rows = exterior_rows(scope, subprocess.check_output([exe], input=requests, text=True))
    requests = "".join(key+"\n" for key, _ in jobs(rows))
    centers(rows, subprocess.check_output([exe], input=requests, text=True))
    return rows


def summary(rows):
    result = {}
    for b, p in SCOPE.items():
        cases = [r for r in rows if r["base"] == b]
        hits = [z for r in cases for z in r["neutral"]]
        positive = [z for z in hits if any("example" in c for c in z["centers"])]
        result[b] = {"last_period": p, "schedules": sum(r["schedules"] for r in cases),
                     "vertices": sum(r["vertices"] for r in cases),
                     "edges": sum(r["edges"] for r in cases),
                     "neutral": len(hits), "successful": len(positive),
                     "periods": sorted({len(z["bits"]) for z in positive})}
    return result


def run(bin_dir=None):
    with executable("paired_periods", bin_dir=bin_dir) as exe:
        rows = solve(exe, SCOPE)
    return {"paired_sha256": digest(paired.__file__), "producer_sha256": digest(__file__),
            "native_sha256": {name: digest(ROOT/"scripts"/name)
                              for name in ("paired_graph.hpp", "paired_periods.cpp")},
            "summary": summary(rows), "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--bin-dir", type=Path)
    args = parser.parse_args()
    report = run(args.bin_dir)
    data = json.dumps(report, indent=2) + "\n"
    if args.write:
        REPORT.write_text(data)
    check(data == REPORT.read_text(), "paired period report mismatch")
    for b, row in report["summary"].items():
        print("base", b, "positive periods", row["periods"])
