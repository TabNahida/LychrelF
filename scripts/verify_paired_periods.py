#!/usr/bin/env python3
"""Check coverage, endpoint walks, the centered cuts and every literal example."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.native import executable  # noqa: E402

SOURCE = ROOT / "scripts/audit_paired_periods.cpp"
PRIMARY = ROOT / "results/paired_periods.json"
REPORT = ROOT / "results/paired_periods_audit.json"
LAST = (29, 11, 21, 23, 21, 17, 19, 23, 17, 13, 19, 15, 21, 13)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def check(truth, message):
    if not truth:
        raise ValueError(message)


def read():
    data = json.loads(PRIMARY.read_text())
    check(data["paired_sha256"] == digest(ROOT / "lychrelf/paired.py"), "paired module")
    check(data["producer_sha256"] == digest(ROOT / "scripts/certify_paired_periods.py"),
          "producer digest")
    check(data["native_sha256"] == {f: digest(ROOT/"scripts"/f)
                                    for f in ("paired_graph.hpp", "paired_periods.cpp")},
          "native digest")
    return data


def inputs(data):
    exterior = [f"E {b} {last}" for b, last in enumerate(LAST, 3)]
    centers = []
    for row in data["rows"]:
        b = row["base"]
        for hit in row["neutral"]:
            bits, carries = hit["bits"], hit["carries"]
            for parity in (0, 1):
                all_nodes = int(b == 6 and len(bits) == 12)
                centers.append(f"C {b} {bits} {carries} {parity} {all_nodes}")
    return "\n".join(exterior + centers) + "\n"


def decode(lines):
    outer = {}
    neutral = {}
    center = {}
    for line in lines.splitlines():
        marker, radix, *args = line.split()
        b = int(radix)
        if marker == "E":
            p, g, n, v, e = map(int, args)
            key = b, p, g
            check(key not in outer, "duplicate graph")
            outer[key] = n, v, e
        elif marker == "N":
            o, c, w = args
            key = b, o, c
            check(key not in neutral, "duplicate neutral cut")
            neutral[key] = int(w)
        else:
            check(marker == "C", "unknown audit record")
            o, c, parity, edges, *rest = args
            key = b, o, c, int(parity)
            check(key not in center and rest and not len(rest) % 2, "duplicate or short center")
            stages = list(map(int, rest[::2]))
            caps = {str(i): int(n) for i, n in enumerate(rest[1::2]) if int(n)}
            center[key] = int(edges), stages, caps
    return outer, neutral, center


def coefficients(b, x, digit, mid, y):
    """Polynomial for x d^k mid e^k y, in z=b^k, with e=b-1-d."""
    num = lambda s: int(s, b) if s else 0
    d = int(digit == b-1)
    check(digit in (0, b-1), "nonneutral run")
    t, u = b**len(mid), b**len(y)
    return (num(x)+d)*t*u, (num(mid)-d*t+(1-d))*u, num(y)-(1-d)*u


def verify_example(b, hit, center):
    bits = hit["bits"]
    sample = center["example"]
    rows = sample["phases"]
    check(len(rows) == len(bits), "missing positive phase")
    checks = []
    zero_ok = True
    for i, (x, a, mid, y) in enumerate(rows):
        check(x[0] != "0" and len(x) == len(y) == hit["width"], "bad shell")
        check(a == (b-1)*int(hit["carries"][i-1]), "run orientation")
        m = 2*min(map(int, center["caps"]))+center["odd"]+bits[:i].count("1")
        check(len(mid) == m, "bad center length")
        word = x+mid+y
        zero_ok &= word != word[::-1]
        main = coefficients(b, x, a, mid, y)
        reverse = coefficients(b, y[::-1], b-1-a, mid[::-1], x[::-1])
        nxt = coefficients(b, *rows[(i+1) % len(rows)])
        scale = b**(bits.count("1")//2) if i+1 == len(rows) else 1
        for j, (s, t, u) in enumerate(zip(main, reverse, nxt)):
            check(s+t == u*scale**(2-j), "polynomial mismatch")
        checks.append(main)
    check(sample["first_k"] == int(not zero_ok), "palindrome check")
    return len(checks)


def review(data, lines):
    outer, neutral, center = decode(lines)
    result = {}
    for b, last in enumerate(LAST, 3):
        cases = [r for r in data["rows"] if r["base"] == b]
        counts = [0, 0, 0]
        successes = set()
        tested = checked = seen = accepted = 0
        for row in cases:
            p, g = row["period"], row["growth"]
            check(3 <= p <= last and g % 2 == 0, "parameters")
            stats = outer.pop((b, p, g))
            check(stats == (row["schedules"], row["vertices"], row["edges"]), "outer graph")
            counts = [v+w for v, w in zip(counts, stats)]
            for cut in row["neutral"]:
                tested += 1
                o, c = cut["bits"], cut["carries"]
                check(len(o) == p and o.count("1") == g, "schedule")
                check(neutral.pop((b, o, c)) == cut["width"], "outer distance")
                check([x["odd"] for x in cut["centers"]] == [0, 1], "parities")
                positive = False
                for study in cut["centers"]:
                    n, stages, caps = center.pop((b, o, c, study["odd"]))
                    check(stages == study["levels"] and caps == study["caps"], "center layers")
                    check(study["exhaust"] == (b == 6 and p == 12), "search type")
                    check(bool(caps) == ("example" in study), "witness")
                    if not caps or study["exhaust"]:
                        check(n == study["edges"] and sum(stages) == study["vertices"], "graph")
                    else:
                        check(n == 0 and min(map(int, caps)) == len(stages)-1, "shortest layer")
                    seen += sum(stages)
                    if caps:
                        positive = True
                        checked += verify_example(b, cut, study)
                if positive:
                    successes.add(p)
                    accepted += 1
        comp = dict(last_period=last, schedules=counts[0], vertices=counts[1], edges=counts[2],
                    neutral=tested, successful=accepted, periods=sorted(successes))
        check(comp == data["summary"][str(b)], "summary")
        result[str(b)] = dict(**comp, center_states_tested=seen, polynomials=checked)
    check(not outer and not neutral and not center, "missing cases")
    check(set(result) == set(data["summary"]), "unexpected bases")
    return {"source_sha256": digest(SOURCE), "primary_sha256": digest(PRIMARY),
            "unquotiented": True, "summary": result}


def audit(data, bin_dir=None):
    with executable(SOURCE.stem, bin_dir=bin_dir) as exe:
        output = subprocess.check_output([exe], input=inputs(data), text=True)
    return review(data, output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument('--bin-dir', type=Path)
    args = parser.parse_args()
    result = audit(read(), args.bin_dir)
    text = json.dumps(result, indent=2) + "\n"
    if args.write:
        REPORT.write_text(text)
    check(REPORT.read_text() == text, "paired audit mismatch")
    print("Verified", len(result["summary"]), "bases and all positive polynomial identities")
