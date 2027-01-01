"""How many zeros delay a palindrome between two copies of decimal 196?

Check the lower tree on arbitrary completions, a concrete attaining middle
at each padding, and the shortest witnesses independently of the tree.
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
import lzma
from math import prod
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_seven_pairs as pairs  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

d = pairs.dd
ENGINE = pairs.ENGINE/"decimal_padded"
TABLE = ROOT/"results/decimal_padded.txt.xz"
REPORT = ROOT/"results/decimal_padded.json"
PROOF = ROOT/"results/decimal_padded_lean.json"
MODULES = pairs.MODULES+("Padded196", "PaddedLevels")
EXAMPLES = ("", "8", "004", "09", "00005966", "0007", "009", "094", "1901199",
            "0097998", "06110899999", "0000003251925", "10001794419",
            "000022508", "0062009942", "03000215099", "30100000200359939")
LAST_SHORTEST = 15
CARRIES = "1000010001110000010101100000100"


def pattern(k):
    check(k >= 0, "negative padding")
    return bytes((7, 18, 7))+bytes(k)


def start(k, middle):
    check(k >= 0 and all(z in "0123456789" for z in middle), "invalid input")
    side = "0"*k
    return "196"+side+middle+side+"196"


def expiry(x, steps):
    for t in range(1, steps+1):
        x = str(int(x)+int(x[::-1]))
        if x == x[::-1]:
            return t, x
    return 0, None


def read_tree(lines):
    nodes = [(b"", 0, ())]
    roots = {}
    for line in lines:
        if line.startswith("! "):
            _, k, t, i = line.split()
            k, t, i = int(k), int(t), int(i)
            check(0 < i < len(nodes) and nodes[i][:2] == (pattern(k), t-1) and
                  len(nodes[i][2]) != 1, "root")
            check(not roots or (k > max(roots) and t > roots[max(roots)][0]), "unordered roots")
            roots[k] = t, i
        else:
            check(not roots, "node after a root")
            pairs.read_node(line, nodes, 200)
    check(0 in roots, "missing base case")
    return nodes, roots


def lower():
    with lzma.open(TABLE, "rt", encoding="ascii") as src:
        return read_tree(src)


def bound(roots, k):
    left = max(j for j in roots if j <= k)
    return left, roots[left][0]


def path(k, limit):
    """Compute an earliest free path by backward recursion on the remaining steps."""
    q = pattern(k)
    for t in range(1, limit+1):
        if not d.safe(q, t, 2, True):
            break
    else:
        raise ValueError("no free path")
    bits = ""
    for j in reversed(range(t)):
        for a, (same, y, _) in enumerate(d.edges(q)):
            if same or not d.safe(y, j, 2, True):
                bits += str(a)
                q = y
                break
        check(same == (j == 0), "incorrect time")
    return bits


def trace(k, bits):
    q, lock, words = pattern(k), 2, []
    for i, c in enumerate(bits):
        check(c in "01" and lock in (2, int(c)), "carry rule")
        same, q, lock = d.edges(q)[int(c)]
        check(same == (i+1 == len(bits)), "not a first mark")
        words.append(d.encode(q))
    return words


def real_path(k, middle, steps):
    """Extract the carry at this cut directly from each whole addition."""
    word = start(k, middle)
    bits = ""
    for _ in range(steps):
        u, v = int(word), int(word[::-1])
        unit = 10**(len(word)-(3+k))
        bits += str((u % unit + v % unit)//unit)
        word = str(u+v)
    trace(k, bits)
    return bits


def unrestricted(nodes, q, t):
    """A proof without a split also excludes paths of freely chosen carries.

    Such a path at a longer cut projects to one at any shorter prefix.
    A split would impose a consistency condition absent in the free model.
    """
    bare = [True]
    for _, _, ids in nodes[1:]:
        bare.append(len(ids) == 2 and all(bare[j] for j in ids))
    return any(bare[i] and n == t-1 and q.startswith(part)
               for i, (part, n, _) in enumerate(nodes))


def free_path(k, t, z, nodes):
    if unrestricted(nodes, pattern(k), t):
        return real_path(k, z, t)
    return path(k, t)


def expand(profile, reverse=False):
    check(profile and profile[-1] in "_0123456789", "middle code")
    q = d.decode(profile[:-1])
    a = "".join(str(max(0, x-9)) for x in q)
    b = "".join(str(min(9, x)) for x in q)
    if reverse:
        a, b = b, a
    return a+profile[-1].strip("_")+b[::-1]


def literal(k, t, m):
    """Test every middle length through m with the opposite digit split."""
    hits = []
    for r in range(m+1):
        for a in product(d.ALPHABET, repeat=r//2):
            for z in "0123456789" if r%2 else "_":
                code = "".join(a)+z
                h, _ = expiry(start(k, expand(code, True)), t)
                if h:
                    check(h == t and r == m, "earlier hit or shorter completion")
                    hits.append(code)
    return hits


def profile_count(m):
    return 19**(m//2)*(10 if m%2 else 1)


def blocks(k, t, m, size=1_000_000):
    for r in range(m+1):
        total = profile_count(r)
        for lo in range(0, total, size):
            yield k, t, r, lo, min(lo+size, total)


def replay_block(job):
    k, t, r, a, b = job
    args = [ENGINE, str(k), str(t), str(r), "--audit", str(a), str(b)]
    lines = subprocess.check_output(args, text=True).splitlines()
    check(lines and int(lines[-1]) == b-a, "incomplete scalar audit")
    check(all(len(w) == r//2+1 and w.endswith("_") == (r%2 == 0)
              for w in lines[:-1]), "wrong profile width")
    return lines[:-1]


def independent(k, t, m, jobs):
    if k <= 9:
        return literal(k, t, m)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return [w for row in pool.map(replay_block, blocks(k, t, m)) for w in row]


def shortest(k, t, example, verify=False, jobs=1):
    m = len(example)
    src = subprocess.check_output([ENGINE, str(k), str(t), str(m)], text=True)
    lines = iter(src.splitlines())
    tests = 0
    for j in range(m+1):
        r, cases, n = map(int, next(lines).split())
        check(r == j and cases == profile_count(j), "wrong profile count")
        check(0 <= n <= cases and (n > 0) == (j == m), "wrong first width")
        tests += cases
    hits = list(lines)
    check(n == len(hits) and hits == sorted(set(hits)), "duplicate or missing profiles")
    if verify:
        check(hits == independent(k, t, m, jobs), "independent replay disagrees")
    count = 0
    for code in hits:
        word = expand(code)
        check(len(word) == m and expiry(start(k, word), t)[0] == t, "bad completion")
        count += prod(min(q+1, 19-q) for q in d.decode(code[:-1]))
    check(min(map(expand, hits)) == example, "not the smallest witness")
    return dict(shortest=m, tested=tests, profiles=hits, middles=count)


def summary(verify=False, jobs=1):
    nodes, roots = lower()
    data = []
    for k, z in enumerate(EXAMPLES):
        left, t = bound(roots, k)
        x = start(k, z)
        h, y = expiry(x, t)
        check(h == t, "wrong upper bound")
        bits = free_path(k, t, z, nodes)
        key = dict(zeros=k, first=t, lower_from=left, middle=z, start=x, palindrome=y,
                   free=len(bits), path=bits)
        if k <= LAST_SHORTEST:
            key.update(shortest(k, t, z, verify, jobs))
        data.append(key)
    check(data[9]["path"] == CARRIES, "changed free path")
    return dict(archive=d.db.digest(TABLE), nodes=len(nodes)-1,
                splits=sum(len(ids) == 19 for _, _, ids in nodes),
                roots={str(k): [t, i] for k, (t, i) in roots.items()},
                rows=data, false_history=trace(9, CARRIES))


def programs(nodes, roots, size=2200):
    parent = MODULES[-1]
    for a in range(1, len(nodes), size):
        b = min(a+size, len(nodes))
        name = "PaddedCases"+str(a//size)
        body = [f"import {parent}", "namespace DecimalDelay.Padded196",
                "set_option maxRecDepth 8192", "set_option maxHeartbeats 16000000", ""]
        body.extend(pairs.lean_node(nodes, j) for j in range(a, b))
        if b == len(nodes):
            for k, (t, i) in roots.items():
                body.append(f"\ntheorem lower{k} : Safe (pattern {k}) false {t-1} := b{i}")
            for k, z in enumerate(EXAMPLES):
                left, t = bound(roots, k)
                digits = "["+",".join(z)+"]"
                body.append(f"\ntheorem exact{k} : Exact {k} {t} {digits} :=\n"
                            f"  certify (fuel := 160) (inherited lower{left} (by decide)) "
                            "(by decide +kernel)")
            for k, (t, _) in roots.items():
                if k:
                    lo = bound(roots, k-1)[1]
                    body.append(f"\ntheorem threshold{k} : Threshold {k} {lo} {t-1} :=\n"
                                f"  sharp lower{k} (by decide) exact{k-1}")
        body.extend(["", "end DecimalDelay.Padded196", ""])
        yield name, "\n".join(body)
        parent = name


def proof(folder, write):
    from scripts import proof_replay as pr
    k = pr.replay.Kernels(folder)
    sources = {}
    for module in MODULES:
        path = ROOT/"formal"/(module+".lean")
        shutil.copyfile(path, folder/path.name)
        k.compile(module)
        sources["formal/"+path.name] = pr.replay.digest(path)
    nodes, roots = lower()
    generated = {}
    for name, text in programs(nodes, roots):
        path = folder/(name+".lean")
        path.write_text(text)
        generated[path.name] = pr.replay.digest(path)
        print("Compiling", name, flush=True)
        k.compile(name)
    names = ["exact"+str(i) for i in range(len(EXAMPLES))]+["lower"+str(j) for j in roots]
    names += ["threshold"+str(k) for k in roots if k]
    names += ["formula", "initial", "recorded", "inherited", "false_path", "certify",
              "reference", "transfer", "reframe", "threshold"]
    keys = ["DecimalDelay.Padded196."+s for s in names]
    data = pr.verify_export(k, name, keys)
    data.update(inputs=sources, programs=generated, certificate=pr.replay.digest(TABLE))
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true", help="audit every profile by integer or scalar replay")
    mode.add_argument("--lean", action="store_true", help="regenerate and replay Lean proofs")
    p.add_argument("--jobs", type=int, default=1, help="parallel scalar replays for --verify")
    args = p.parse_args()
    if not 1 <= args.jobs <= 128:
        p.error("--jobs must be between 1 and 128")
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof(Path(tmp), args.write)
        return
    data = summary(args.verify, args.jobs)
    store(REPORT, data, args.write)
    for row in data["rows"]:
        print(row["zeros"], row["first"], row["start"])


if __name__ == "__main__":
    main()
