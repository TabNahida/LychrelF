#!/usr/bin/env python3
"""Audit complete binary covers using sets of attainable digits and concrete bridges."""
import argparse
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
VISITS = {1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 53}
GROW = {5, 7, 9, 13, 15, 17, 20, 23, 25, 27, 29, 31, 33, 35, 38, 40, 42, 45, 48, 50, 52}
CLOCK = range(2, 54)


def check(ok, why):
    if not ok:
        raise ValueError(why)


def boundary(m):
    tape = [6*int(i in GROW) for i in CLOCK]
    if m == 1:
        tape[48:51] = [35, 3, 7]
    if m == 2:
        tape = [0]*52
    return tape


def word(m, d):
    check(0 <= m <= 2 and 0 <= d <= 2 and (m, d) != (2, 1), "transition")
    return "0" if m == 2 else "10001"+"0"*(19 if d == 1 else 21)


def code(tape):
    return sum(v << (6*j) for j, v in enumerate(tape))


def fixed(v):
    return frozenset([v])


@cache
def add(x, y):
    return frozenset(a+b for a in x for b in y)


@cache
def column(x, c):
    sums = add(x, c)
    return frozenset(z//10 for z in sums), frozenset(z % 10 for z in sums)


def verify_leaf(m, s, d):
    # Propagate sets without completing digit intervals on a wrap.
    n = len(s)
    cut = 0
    if d != 3:
        part = word(m, d)
        check(s.startswith(part+str(int(d != 2))), "shape")
        cut = len(part)
    q = [fixed(2*int(c)) for c in s]
    known = bool(cut)
    for i, b, goal in zip(CLOCK, boundary(m), boundary(d), strict=True):
        high = [None]*n + [frozenset([0, 1])]
        upper = [fixed(b//4)]+[None]*n
        for j in reversed(range(n)):
            high[j], upper[j+1] = column(q[j], high[j+1])
        if b//2 % 2 not in high[0]:
            return False
        c = fixed(b % 2)
        grow = int(i in GROW)
        for j, x in enumerate(q):
            c, low = column(x, c)
            y = upper[j+1-grow]
            if i in VISITS:
                both = low & y
                if not both:
                    return False
                q[j] = frozenset(2*v for v in both)
            else:
                q[j] = add(low, y)
            if j+1 == cut:
                possible = {l+2*h+4*grow*u for l in c for h in high[cut] for u in upper[cut]}
                known &= possible == {goal}
    check(known, "unresolved")
    return True


def bridge(m, d, raw):
    s = word(m, d)
    states = [[ord(c)-65 for c in z] for z in raw]
    check(len(states) == len(s)+1 and all(len(row) == 52 and all(0 <= z < 40 for z in row)
                                            for row in states), "bridge size")
    check(states[0] == boundary(m) and states[-1] == boundary(d), "ends")
    for j, c in enumerate(s):
        q = 2*int(c)
        for i, a, b in zip(CLOCK, states[j], states[j+1], strict=True):
            h, r = divmod(q+b//2 % 2, 10)
            t, l = divmod(q+a % 2, 10)
            check(a//2 % 2 == h and b % 2 == t, "carry")
            check(b//4 == (r if i in GROW else 0), "shift")
            y = a//4 if i in GROW else r
            check(i not in VISITS or y == l, "palindrome")
            q = l+y
    return [code(v) for v in states[1:]]


def source(mode, leaves):
    out = ["import StripProgram", "", "/-! Generated exhaustive prefix partition. -/",
           "namespace FourPhase.Strip", "set_option maxRecDepth 64000",
           "set_option maxHeartbeats 400000000", ""]
    counter = 0
    def emit(s, members):
        nonlocal counter
        check(members and all(v.startswith(s) for v in members), "gap")
        if s in leaves:
            check(len(members) == 1, "overlap")
            return "(.leaf "+str(leaves[s])+")", None
        left, right = [emit(s+c, [v for v in members if v[len(s)] == c]) for c in "01"]
        term = "(.branch "+left[0]+" "+right[0]+")"
        if len(members) < 12 and len(s) > 1 and not (left[1] or right[1]):
            return term, None
        name = f"part{mode}_{counter}"
        proof = f"proved{mode}_{counter}"
        counter += 1
        path = "["+",".join(s)+"]"
        out.extend([f"def {name} : Cover := {term}",
                    f"theorem {proof} : check {mode} {path} {name} = true := by"])
        if left[1] or right[1]:
            out.extend([f"  rw [{name},check,Bool.and_eq_true]",
                        "  constructor", *["  · "+("exact "+p if p else "decide +kernel")
                                             for _, p in (left, right)]])
        else:
            out.append("  decide +kernel")
        out.append("")
        return name, proof
    term, proof = emit(str(int(mode != 2)), list(leaves))
    out.extend([f"theorem complete{mode} : ∃ tree, check {mode} [letter {mode}] tree = true :=",
                f"  ⟨{term},{proof}⟩", "", f"#print axioms FourPhase.Strip.complete{mode}",
                "end FourPhase.Strip"])
    return "\n".join(out)+"\n"


def paths(bridges):
    out = ["import StripBridge", "", "/-! Generated paths, one for each possible transition. -/",
           "namespace FourPhase.Strip", "set_option maxRecDepth 64000",
           "set_option maxHeartbeats 400000000", ""]
    keys = [(m, d) for m in range(3) for d in range(3) if (m, d) != (2, 1)]
    check(sorted(bridges) == keys, "bridges")
    for m, d in keys:
        vs = ",\n    ".join(map(str, bridges[m, d]))
        out += [f"theorem path{m}{d} : Bridge {m} {d} := by",
                f"  apply passes_sound (vs:=[{vs}])", "  decide +kernel", ""]
    out += ["theorem all_paths {m d : Nat} (p : allowed m d) : Bridge m d := by",
            "  unfold allowed at p",
            "  rcases (show m=0 ∨ m=1 ∨ m=2 by omega) with rfl|rfl|rfl <;>",
            "    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl"]
    out += [f"  · exact path{m}{d}" if (m, d) in keys else "  · omega"
            for m in range(3) for d in range(3)]
    out += ["", "#print axioms FourPhase.Strip.all_paths", "end FourPhase.Strip"]
    return "\n".join(out)+"\n"


def validate(raw):
    prefix = [{}, {}, {}]
    bridges = {}
    for line in raw.decode("ascii").splitlines():
        op, mode, key, *parts = line.split()
        m = int(mode)
        check(0 <= m <= 2, "start")
        if op == "B":
            d = int(key)
            check((m, d) not in bridges, "duplicate")
            bridges[m, d] = bridge(m, d, parts)
        else:
            check(op == "L" and set(key) <= {"0", "1"} and len(parts) == 1 and
                  2 <= len(key) <= 50 and key not in prefix[m], "leaf")
            prefix[m][key] = int(parts[0])
    files = {"StripPaths.lean": paths(bridges)}
    stats = []
    for m, leaves in enumerate(prefix):
        files[f"StripPart{m}.lean"] = source(m, leaves)
        actual = sum(verify_leaf(m, s, d) for s, d in leaves.items())
        counts = Counter(leaves.values())
        stats.append(dict(mode=m, leaves=len(leaves), depth=max(map(len, leaves)),
                          impossible=counts[3], exits=len(leaves)-counts[3],
                          surviving_set_test=actual))
    return stats, files


def native(compiler):
    with tempfile.TemporaryDirectory() as folder:
        prog = Path(folder)/"intervals"
        flags = ["-O3"] if compiler == "g++" else ["-O2", "-fsanitize=undefined",
                                                "-fno-sanitize-recover=all"]
        subprocess.run([compiler, "-std=c++20", "-Wall", "-Wextra", "-Werror", *flags,
                        ROOT/"intervals.cpp", "-o", prog], check=True)
        return subprocess.check_output([prog])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--saved", action="store_true")
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    name = ROOT/"strips.txt"
    raw = name.read_bytes()
    if not args.saved:
        check(raw == native("g++") == native("clang++"), "compiler disagreement")
    stats, files = validate(raw)
    control = []
    for why, data in [("gap", raw.split(b"\n", 1)[1]),
                      ("shape", raw.replace(b"L 0 11 3", b"L 0 11 1")),
                      ("ends", raw.replace(b"B 2 2 A", b"B 2 2 B"))]:
        try:
            validate(data)
        except ValueError as e:
            check(str(e) == why, "wrong rejection "+str(e))
            control.append(why)
        else:
            raise ValueError("damaged certificate accepted")
    for filename, content in files.items():
        file = ROOT/filename
        if args.write:
            file.write_bytes(content.encode())
        check(file.read_bytes() == content.encode(), filename)
    names = [name, Path(__file__), ROOT/"intervals.cpp", *(ROOT/k for k in files)]
    report = dict(partitions=stats, rejected=control, paths=8,
                  sha256={p.name: sha256(p.read_bytes()).hexdigest() for p in names})
    result = ROOT/"strips.json"
    if args.write:
        result.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    check(report == json.loads(result.read_bytes()), "report")
    print("Verified three interval covers by digit sets, eight bridges and four Lean sources.")
    print(stats)
    print("Rejected", ", ".join(control))


if __name__ == "__main__":
    main()
