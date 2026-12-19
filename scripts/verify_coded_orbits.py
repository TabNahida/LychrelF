#!/usr/bin/env python3
"""Check all 44 phase rows by integer arithmetic and optionally run Lean."""
import argparse
from hashlib import sha256
import itertools
import json
import math
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf import base6, ternary  # noqa: E402
from scripts.verify_ternary import SHORT, SEED, step, verify as check_short  # noqa: E402

PROOF = ROOT / "formal/CodedLychrel.lean"
REPORT = ROOT / "results/coded_orbits.json"
LEAN_REPORT = ROOT / "results/coded_orbits_lean.json"
TOOLCHAIN = "leanprover/lean4:v4.35.0"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def model(name):
    if name == "Ternary":
        b, schedule, carries = 3, ternary.GROWTH, ternary.CARRIES
        table = ternary.phases()
    else:
        b, schedule, carries = 6, "01"*6, ("10" if name == "A" else "01")*6
        def change(w):
            return base6.flip(w) if name == "B" else w
        table = [(ends, change(mid), tuple((change(x), change(y)) for x, y in tiles))
                 for ends, mid, tiles in zip(base6.ENDS[name]*3, base6.cores(), base6.BLOCKS*3)]
    rows = []
    odd = 0
    for (ends, mid, tiles), delta, c in zip(table, map(int, schedule), map(int, carries)):
        up, down = delta * (1-odd), delta * odd
        odd ^= delta
        rows.append((ends, mid, tiles, (b**up, c*(b-1)*up, c, 1-c, (1-c)*(b-1)*down,
                                        bool(down))))
    require(len(rows) == len(schedule) and odd == 0, "missing phases")
    return b, rows


def read_literals(text):
    return [digits.replace(",", "") for digits in re.findall(r"\[([0-5](?:,[0-5])*)\]", text)]


def compare_table(name, b, table):
    """Bind each displayed numeric constant to the standalone Lean file."""
    part = PROOF.read_text().split("\nnamespace " + name + "\n")[1].split("\nend " + name)[0]
    rows = re.findall(r"^def row(\d+) : Phase (\d+) :=\n(.*?)(?=\n\n)", part, re.M | re.S)
    require(len(rows) == len(table), "missing Lean row")
    for i, ((j, radix, text), ((x, y), mid, tiles, data)) in enumerate(zip(rows, table)):
        require((int(j), int(radix)) == (i, b), "row index")
        require(read_literals(text) == [x, y, mid] + [s for tile in tiles for s in tile],
                f"Lean table mismatch {name} {i}")
        require(text.endswith(", ".join(str(q).lower() for q in data) + "⟩"), "coefficients")
    if name == "Ternary":
        words = read_literals(part.split("def entrance :")[1].split("\n\n")[0])
        w = SHORT
        require(len(words) == 39, "entrance length")
        for word in words:
            require(word == w and w != w[::-1], "entrance mismatch")
            w = step(w)
        (x, y), mid, _, _ = table[4]
        require(w == x + mid + y, "missing phase-four entrance")


def check_rows(b, rows):
    """Natural-number equalities used in the gluing lemma."""
    def val(s):
        return int(s, b) if s else 0
    for i, (ends, mid, blocks, data) in enumerate(rows):
        (X, Y), center, tiles, _ = rows[(i+1) % len(rows)]
        a, u, v, f, g, grow = data
        left, right = tiles[0] if grow else ("", "")
        t, m = b**len(left), b**len(mid)
        require(len(left) == len(right) and val(right) == g, "new pair")
        require(m*a == b**len(center)*t, "center width")
        require(val(mid) + val(mid[::-1]) + u*m + v == val(center)*t + f*m + g,
                "core equality")
        for (x, y), (l, r) in zip(blocks, tiles):
            require(len(x) == len(y) == len(l) == len(r), "block lengths")
            z = b**len(x)
            require(val(x) + val(y[::-1]) + f + u*z == f*z + a*val(l) + u, "block high")
            require(val(y) + val(x[::-1]) + z*g + v == t*val(r) + g + z*v, "block low")
        x, y = ends
        require(len(x) == len(y) == len(X) == len(Y) and x[0] != "0" and x != y[::-1],
                "shell mismatch")
        require(val(x) + val(y[::-1]) + f == a*(t*val(X) + val(left)) + u, "shell high")
        require(val(y) + val(x[::-1]) == val(Y) + b**len(x)*v, "shell low")
        if i and x[:4] == rows[0][0][0][:4] and len(mid) % 2 == len(rows[0][1]) % 2:
            require(len(mid) == len(rows[0][1]) and mid != rows[0][1], "phase ambiguity")


def split_weight(w, canonical=False):
    require(len(w) % 2 == 0, "unpaired word")
    sums = [int(a)+int(b) for a, b in zip(w[:len(w)//2], w[::-1])]
    if canonical:
        require(any(q % 2 for q in sums), "no guaranteed mismatch")
    return math.prod(3 - abs(2-q) - int(canonical and not i and q < 3)
                     for i, q in enumerate(sums))


def ternary_counts():
    require(ternary.phase() == SEED, "standalone seed")
    require(ternary.phases()[0][2] == ternary.TILES, "initial letters")
    factors = [split_weight(x+y) for x, y in ternary.TILES]
    require(factors == [3, 331776, 1327104], "pair weights")
    def recurrence(a, b, orbit):
        c = [1]
        for j in range(1, 101):
            c.append(a*c[-1] + (b*c[-22] if j >= 22 else 0) - int(orbit and j == 6))
        return c
    def bracket(a, b, l):
        def p(q):
            return (q - a*10**6)*q**21 - b*10**132
        require(p(l) < 0 < p(l+1), "root bracket")
    bracket(1, 2, 1136405)
    bracket(3, sum(factors[1:]), 3000158)
    return {"split_factor": split_weight(SEED, True), "tile_factors": factors,
            "orbit_counts": recurrence(1, 2, True),
            "split_multipliers": recurrence(3, sum(factors[1:]), False)}


def verify():
    check_short()
    totals = {}
    for name in ("Ternary", "A", "B"):
        b, rows = model(name)
        check_rows(b, rows)
        compare_table(name, b, rows)
        totals[name] = {"base": b, "period": len(rows),
                        "insertions": sum(row[-1][-1] for row in rows),
                        "wrappers": len(rows)*3}
    for family in ("A", "B"):
        other = "B" if family == "A" else "A"
        require(all(x[:4] != base6.ENDS[family][0][0][:4] for x, _ in base6.ENDS[other]),
                "cross-family prefix")
    tested = 0
    for n in range(5):
        for code in itertools.product("012", repeat=n):
            for k in (0, 1, 7):
                w = "".join(code)
                x = ternary.phase(w, k)
                for i in range(40):
                    require(x != x[::-1], "palindrome")
                    x = step(x)
                    require(x == ternary.phase(w, k, i+1), "direct addition")
                    tested += 1
                require(x == ternary.phase(w, k+12), "double return")
    return {"lean_sha256": sha256(PROOF.read_bytes()).hexdigest(), "tables": totals,
            "ternary_literal_controls": tested, "ternary": ternary_counts()}


def lean():
    """Run the kernel checks with the installed release. No library download."""
    command = ["lean", "+" + TOOLCHAIN]
    version = subprocess.check_output(command + ["--version"], text=True).strip()
    proc = subprocess.run(command + [str(PROOF)], capture_output=True, text=True, check=False)
    require(proc.returncode == 0, proc.stdout + proc.stderr)
    lines = proc.stdout.strip().splitlines()
    theorems = ["Coded.Ternary.shorter"]
    for name in ("Ternary", "A", "B"):
        theorems.extend(f"Coded.{name}.{key}" for key in
                        ("disjoint", "returns", "every_code", "arbitrarily_large", "seed"))
    theorems.append("Coded.different_shells")
    suffix = " depends on axioms: [propext, Classical.choice, Quot.sound]"
    require(lines == [f"'{name}'" + suffix for name in theorems], "unexpected axioms or warnings")
    require(not proc.stderr, proc.stderr)
    return {"version": version, "lean_sha256": sha256(PROOF.read_bytes()).hexdigest(),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "kernel_checked": theorems}


def save(result, path, write):
    text = json.dumps(result, indent=2) + "\n"
    if write:
        path.write_text(text)
    require(path.read_text() == text, "report mismatch for " + path.name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    save(verify(), REPORT, args.write)
    print("Checked all 44 rows, 132 wrappers and the short ternary seed")
    if args.lean:
        save(lean(), LEAN_REPORT, args.write)
        print("Checked 17 Lean declarations with the standard axioms")
