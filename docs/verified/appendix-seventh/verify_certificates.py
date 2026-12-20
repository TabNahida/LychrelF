#!/usr/bin/env python3
"""Check an adaptive prefix certificate via integer arithmetic."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import argparse
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def check(cond, reason):
    if not cond:
        raise ValueError(reason)


def sums(code):
    word = []
    while code:
        code, q = divmod(code, 19)
        word.append(q)
    return word[::-1]


def inspect(src, a, b, max_depth):
    caps = {}
    leaves = {}
    counts = Counter()
    slots = 0
    for line in src.splitlines():
        k, v, price = map(int, line.split())
        check(1 <= k <= max_depth and 19**(k-1) <= v < 19**k and
              price >= 0 and v not in leaves, "row")
        leaves[v] = price
        slots += 19**(max_depth-k)
        counts[k] += 1
        while v:
            if v in caps and caps[v] >= price:
                break
            caps[v] = price
            v //= 19
    check(slots == 18*19**(max_depth-1), "coverage")
    check(all(v//19 not in leaves for v in caps), "prefix overlap")
    # Reconstruct both digit strings by arithmetic on entire blocks,
    # independently of the two carry sweeps in the C++ generator.
    slack = Counter()
    match = Counter()
    for code, price in leaves.items():
        digits = sums(code)
        k = len(digits)
        lo = sum(q*10**i for i, q in enumerate(digits))
        low = str(lo % 10**k).zfill(k)[::-1]
        hi = sum(q*10**i for i, q in enumerate(reversed(digits)))
        for e in (0, 1):
            high = str(hi+e)[:k]
            key = 0
            for x, y in zip(low, high, strict=True):
                key = key*19+int(x)+int(y)
                if key in leaves:
                    break
            paid = int(low == high)
            diff = a+price-b*paid-caps[key]
            check(diff >= 0, "negative slack")
            slack[diff] += 1
            match[paid] += 1
    return dict(numerator=a, denominator=b, depth=max_depth, counts={str(k): v for k, v in sorted(counts.items())},
                states=len(leaves), full=slots, edges=2*len(leaves), tight=slack[0],
                matching=match[1], peak=max(caps.values()), sha256=sha256(src).hexdigest())


def generate(rows, bound=1100, branch=75):
    rate, coefficient = 1, 7
    groups = {}
    cost = {}
    size = Counter()
    depth = 0
    for k, v, p in rows:
        depth = max(depth, k)
        cost[v] = p
        while v:
            size[v] += 1
            u = v//19
            groups.setdefault(u, {})[v % 19] = v
            cost[u] = max(cost.get(u, 0), cost[v])
            v = u
    out = ["""import DecimalGlue

/-! Prices of the adaptive decimal partition. Each terminal row stores
    nineteen byte-sized prices in order of increasing digit sum. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
"""]
    def gen(u, level=0):
        if u not in groups:
            return f"(.leaf {cost[u]})"
        children = groups[u]
        pack = sum(cost[x] << (8*i) for i, x in children.items() if x not in groups)
        sub = [(i, gen(x, level+1)) for i, x in sorted(children.items()) if x in groups]
        if not sub:
            return f"(row {cost[u]} {pack})"
        term = f"(flat {pack})"
        for i, t in reversed(sub):
            term = f"(item {i} {t} {term})"
        if len(sub) >= 7:
            direct = dict(sub)
            term = "(fan "+" ".join(direct.get(i, f"(.leaf {pack >> (8*i) & 255})")
                                     for i in range(19))+")"
        if level == 0:
            out.append(f"def deck : Nat → Tree := {term}")
        else:
            term = f"(.fork {cost[u]} {term})"
            if size[u] >= branch or len(term) > 1150:
                out.append(f"def f{u} : Tree := {term}")
                return "f"+str(u)
            return term
    gen(0)
    files = {}
    out += ["end FourPhase.Prefix.Numeric.CardsSeven", ""]
    files["CardsSeven.lean"] = "\n".join(out)
    prelude = ["""import CardsSeven

/-! The kernel evaluates every leaf. Splits bound peak memory. -/
namespace FourPhase.Prefix.Numeric.CardsSeven
set_option maxRecDepth 24000
set_option maxHeartbeats 128000000
"""]
    def proof(u, digits):
        name = "part"+str(u)
        if u:
            l = sum(z*10**j for j, z in enumerate(digits))
            r = sum(z*10**j for j, z in enumerate(reversed(digits)))
            start = (f"theorem {name} : scan (.fork {cost[0]} deck) {rate} {coefficient} "
                     f"{depth-len(digits)} f{u} {len(digits)} {l} {r} = true := by")
            if size[u] <= bound:
                body.append(start+" decide +kernel")
                return
            lines = [start, "  apply attach", "  apply all19"]
        else:
            lines = [f"\ntheorem checked : Valid {rate} {coefficient} {depth-1} {cost[0]} deck := by", "  apply all18"]
        for i, v in sorted(groups[u].items()):
            if size[v] < branch:
                lines += ["  · decide +kernel"]
            else:
                if u:
                    proof(v, digits+[i])
                lines += ["  · apply takeCell", "    · decide +kernel", f"    · exact part{v}"]
        body.append("\n".join(lines)+"\n")
    imports = []
    for i in range(1,19):
        body = prelude.copy()
        proof(i, [i])
        body += ["end FourPhase.Prefix.Numeric.CardsSeven", ""]
        name = f"CheckSeven{i:02}"
        imports.append("import "+name)
        files[name+".lean"] = "\n".join(body)
    body = imports+["","namespace FourPhase.Prefix.Numeric.CardsSeven"]
    proof(0, [])
    body += ["#print axioms FourPhase.Prefix.Numeric.CardsSeven.checked",
             "end FourPhase.Prefix.Numeric.CardsSeven", ""]
    files["CheckSeven.lean"] = "\n".join(body)
    return files


CASES = [("seventh", "Seven", 1, 7, 10, 9, 59)]
SHARED = ROOT.parent/"appendix-density"


def search(compiler):
    flags = ["-O3"] if compiler == "g++" else ["-O2", "-fsanitize=undefined",
                                                "-fno-sanitize-recover=all"]
    messages = []
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        for part in ("budget", "compact"):
            src = SHARED/("prefix_"+part+".cpp")
            subprocess.run([compiler, "-std=c++20", "-Wall", "-Wextra", "-Werror",
                            *flags, src, "-o", tmp/part], check=True)
        for name, _, a, b, k, _, m in CASES:
            result = b""
            for part, numbers in [("budget", [a, b, k, m]), ("compact", [a, b, m])]:
                task = subprocess.run([tmp/part, *map(str, numbers)], input=result,
                                      capture_output=True)
                check(task.returncode == 0, task.stderr.decode()[-700:])
                messages.append((compiler, name, part, task.stderr.decode().splitlines()[-1]))
                result = task.stdout
            check(result == (ROOT/(name+".txt")).read_bytes(), compiler+" "+name)
    return messages


def controls(src, a, b, k):
    line, rest = src.split(b"\n", 1)
    reasons = []
    for why, data, fee in (("coverage", rest, b), ("row", line+b"\n"+src, b),
                            ("negative slack", src, b+1)):
        try:
            inspect(data, a, fee, k)
        except ValueError as error:
            check(str(error) == why, "wrong rejection "+str(error))
        else:
            raise ValueError("accepted damaged data")
        reasons.append(why)
    return reasons


def verify(name, label, a, b, limit, k, m):
    items = [ROOT/(name+".txt")]
    src = items[0].read_bytes()
    result = inspect(src, a, b, k)
    check(result["peak"] == m, "cap")
    result["rejected"] = controls(src, a, b, k)
    rows = (map(int, line.split()) for line in src.splitlines())
    files = generate(rows)
    for stem, val in files.items():
        item = ROOT/stem
        check(item.read_bytes() == val.encode(), "Lean "+stem)
        items.append(item)
    result["blocks"] = sum(v.count("theorem part") for v in files.values())
    result["search_limit"] = limit
    result["lean"] = {p.name: sha256(p.read_bytes()).hexdigest() for p in items[1:]}
    print("Verified", name, result["states"], "leaves", result["edges"],
          "arrows over", result["full"], "prefixes, maximum", result["peak"], flush=True)
    print("Rejected", ", ".join(result["rejected"]), flush=True)
    return result


def witness(n):
    out = []
    for j in range(1, 19):
        n += int(str(n)[::-1])
        if str(n) == str(n)[::-1]:
            out.append(j)
    check(out == [1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18], "attainment")
    for _, _, a, b, _, _, m in CASES:
        check(max(b*i-a*t for i, t in enumerate(out, 1)) == m, "coefficient")
    return out


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saved", action="store_true")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--parallel", action="store_true")
    args = parser.parse_args()
    common = [Path(__file__), SHARED/"prefix_budget.cpp", SHARED/"prefix_compact.cpp"]
    results = {"files": {p.name: sha256(p.read_bytes()).hexdigest() for p in common},
               "visits_from_10000": witness(10000)}
    if not args.saved:
        with ThreadPoolExecutor(2 if args.parallel else 1) as pool:
            for group in pool.map(search, ("g++", "clang++")):
                for msg in group:
                    print(*msg, flush=True)
    for case in CASES:
        results[case[0]] = verify(*case)
    path = ROOT/"certificates.json"
    if args.write:
        path.write_text(json.dumps(results, sort_keys=True, indent=2)+"\n")
    check(json.loads(path.read_bytes()) == results, "reproduction")
    print("Verified the seventh certificate and the attaining orbit.")
