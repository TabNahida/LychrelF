"""Largest minimum positive decimal palindrome time from seven opposite sums.

One positive-time witness per word gives an upper bound. The cases with
minimum 46 or 47 also have lower proofs. A missing search result never supplies
one. Short witnesses are independently replayed in ordinary decimal digits
by audit_decimal_seven_pairs. Python rechecks all longer exceptions as integers.
"""
from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from itertools import product
import json
import lzma
from math import prod
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_delay as dd  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

FIRST = 19**6
STOP = 19*FIRST
BLOCK = 781926
COUNT = 1083
SLOW = ("F5926II", "F592FII", "F5I26II", "F5I2FII", "F5IB6II", "F5IBFII",
        "FEI26II", "FEI2FII", "FEIB6II", "FEIBFII")
TABLE = ROOT/"results/decimal_seven_pairs.txt.xz"
REPORT = ROOT/"results/decimal_seven_pairs.json"
PROOF = ROOT/"results/decimal_seven_pairs_lean.json"
ENGINE = dd.db.ENGINE


def digits(v, width):
    q = bytearray(width)
    for i in reversed(range(width)):
        v, q[i] = divmod(v, 19)
    check(not v, "word length")
    return bytes(q)


def unpack(code):
    """The even middle comes just before its ten one-digit variants."""
    check(code > 0, "missing witness")
    j, z = divmod(code-1, 11)
    width = 0
    while j >= 19**width:
        j -= 19**width
        width += 1
        check(width <= 6, "bad code")
    return dd.encode(digits(j, width))+"_0123456789"[z]


def time(q, middle, limit=46):
    start = dd.example(q, middle)
    check(len(start) >= 14 and start[0] != "0" and start.isdigit() and
          bytes(int(a)+int(b) for a, b in zip(start[:7], start[::-1])) == q, "prescribed sums")
    x = start
    for t in range(1, limit+1):
        x = str(int(x)+int(x[::-1]))
        if x == x[::-1]:
            return t
    return 0


def ancestral(target, a, b, bit):
    """All sum words giving growth, the requested output sums and interior letter."""
    def solve(prefix, lo, hi, digit):
        i = len(prefix)
        if i == len(target):
            if lo == b and hi == bit and digit == a + bit:
                yield prefix
            return
        need = target[i] - digit
        if not 0 <= need <= 9:
            return
        for nl in (0, 1):
            q = need + 10*nl - lo
            if q < (1 if i == 0 else 0) or q > 18:
                continue
            for nh in (0, 1):
                p = q + nh - 10*hi
                if 0 <= p <= 9:
                    yield from solve(prefix + bytes([q]), nl, nh, p)
    # At a growth step the high digit and outgoing high carry both start at one.
    return solve(b"", 0, 1, 1)


def shortest():
    for bit in (0, 1):
        words = ancestral(dd.decode("6BEB8FI"), 8, 1, bit)
        check(tuple(map(dd.encode, words)) == SLOW, "unexpected predecessor class")
    answer = []
    for w in SLOW:
        q = dd.decode(w)
        x, y = dd.witness(q, "630", 47)
        check(len(x) == 19, "width")
        profiles, count = [], 0
        # All these words have a leading sum of 15, so every split
        # already has a positive first digit.
        for m in range(6):
            for rest in product(dd.ALPHABET, repeat=m//2):
                for z in "0123456789" if m%2 else "_":
                    u = "".join(rest)+z
                    t = time(q, u, 47)
                    if t:
                        check(m == 5 and t == 47, "shorter start or earlier mark")
                        profiles.append(u)
                        count += prod(min(a+1, 19-a) for a in q+dd.decode(u[:-1]))
        check("630" in profiles, "missing profile")
        answer.append(dict(word=w, start=x, palindrome=y, profiles=profiles, count=count))
    check(len({a["palindrome"] for a in answer}) == 1, "different final terms")
    return answer


MODULES = tuple("""
        CodedLychrel EndpointGrowth DyadicGrowth Ordinary MiddleDigits
        MiddleFlat MiddleGrowth MiddleDefect MiddleBound MaximumWord MaximumFactor MaximumTime
        MaximumSplit MaximumCross GuardColumns GuardStep GuardReference GuardTime GuardFirst
        GuardCopy CopyColumns RunCertificate DecimalDelay DecimalWitness
    """.split())


def proof(folder, write):
    from scripts import proof_replay as pr
    modules = MODULES+("DecimalFortySeven", "SevenMerge")
    names = ["hit"+w for w in SLOW]+["seen_seven", "certify"]
    keys = ["DecimalDelay.Seven."+s for s in names]
    keys.extend("DecimalDelay.Merge."+s for s in ("classify", "columns", "center", "meet"))
    data = pr.verify(folder, modules, keys)
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in modules}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.")

# Each code after 638 is stored in order, together with zeros indicating
# words whose independently checked witness is in the exception table.
QUICK = ROOT/"results/decimal_seven_pairs_short.txt.xz"
LOWER = ROOT/"results/decimal_seven_pairs_lower.txt.xz"
LIMIT = 11*(1+19+2*19)
DIRECT = ENGINE/"decimal_seven_pairs"
AUDIT = ENGINE/"audit_decimal_seven_pairs"


def interval(index):
    check(0 <= index < COUNT and FIRST+COUNT*BLOCK == STOP, "block number")
    a = FIRST+index*BLOCK
    return a, a+BLOCK


def codes(args, data=b""):
    return subprocess.check_output([DIRECT, *map(str, args)], input=data)


def digest(data):
    return sha256(data).hexdigest()


def pack(index, data):
    """Compress a fully enumerated block. There is one line per block."""
    a, b = interval(index)
    stream = codes(["pack", a, b], data)
    return f"{index} {digest(data)} ".encode()+stream


def parse_line(index, raw):
    number, key, short = raw.split(b" ", 2)
    check(number == str(index).encode() and len(key) == 64 and short.endswith(b"\n"),
          "missing or disordered block")
    return key.decode("ascii"), short


def expand(index, raw, full=False):
    a, b = interval(index)
    key, short = parse_line(index, raw)
    data = codes([3, 45, a, b]) if full else codes(["expand", a, b], short)
    check(data.count(b"\n") == BLOCK and digest(data) == key, "different witness stream")
    if full:
        check(pack(index, data) == raw, "wrong compact codes")
    return data


def audit(a, b, data):
    """An ordinary-digit check. The opposite split is used for each pair."""
    return subprocess.check_output([AUDIT, str(a), str(b), "45"], input=data)


def parse(a, b, data):
    rows = data.splitlines()
    check(rows[-2].startswith(b"times ") and rows[-1].startswith(b"widths "), "missing totals")
    misses = list(map(int, rows[:-2]))
    times, widths = [list(map(int, x.split()[1:])) for x in rows[-2:]]
    check(len(times) == 47 and times[0] == len(misses) and not times[46] and
          len(widths) == 28 and not any(widths[:14]+widths[22:]) and
          min(times+widths) >= 0 and sum(times) == sum(widths)+len(misses) == b-a,
          "impossible witness counts")
    check(misses == sorted(set(misses)) and all(a <= v < b for v in misses), "missing word order")
    return times, widths, misses


def block(job):
    index, raw, full = job
    a, b = interval(index)
    return audit(a, b, expand(index, raw, full))


def jobs(full):
    with lzma.open(QUICK, "rb") as src:
        for i in range(COUNT):
            yield i, next(src), full
        check(not src.read(1), "extra compact block")


def scan(reports):
    """Every seven-sum word appears once, including every short-search miss."""
    times, widths, holes = Counter(), Counter(), []
    h = sha256()
    checksums = []
    it = iter(reports)
    for i in range(COUNT):
        data = next(it)
        a, b = interval(i)
        t, w, miss = parse(a, b, data)
        h.update(data)
        checksums.append(digest(data))
        times.update(dict(enumerate(t)))
        widths.update(dict(enumerate(w)))
        holes.extend(miss)
    check(next(it, None) is None, "extra block")
    check(times.pop(0) == len(holes) and sum(times.values())+len(holes) == STOP-FIRST,
          "coverage failure")
    return times, widths, holes, h.hexdigest(), checksums


def verify_short(workers, full):
    check(1 <= workers <= 64, "workers")
    # Long compact records tend to be slower. Start them early, then
    # restore base-19 order for the digest. Only the worker threads
    # hold the full streams. The compact records take about 93 MiB.
    work = sorted(jobs(full), key=lambda r: len(r[1]), reverse=True)
    reports = [None]*COUNT
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for n, (job, data) in enumerate(zip(work, pool.map(block, work), strict=True), 1):
            reports[job[0]] = data
            if n % 64 == 0 or n == COUNT:
                print("Checked", n, "of", COUNT, "blocks.", flush=True)
    return scan(reports)


def rows():
    previous = FIRST-1
    with lzma.open(TABLE, "rt", encoding="ascii") as src:
        for line in src:
            key, t, middle = line.split()
            v = int(key)
            check(previous < v < STOP and 1 <= int(t) <= 47, "order or time")
            previous = v
            yield v, int(t), middle


def check_middle(v, t, middle):
    q = digits(v, 7)
    check(time(q, middle, t) == t, "different first palindrome time for "+dd.encode(q))
    return 14+2*(len(middle)-1)+(middle[-1] != "_")


def lookup(w):
    q = dd.decode(w)
    check(len(q) == 7 and q[0], "expected seven sums with a positive first sum")
    v = int(w, 19)
    code = int(codes([3, 45], f"{v}\n".encode()))
    if code:
        middle = unpack(code)
        t = time(q, middle)
    else:
        t, middle = next((t, s) for u, t, s in rows() if u == v)
    check(t > 0, "invalid short code")
    x, y = dd.witness(q, middle, t)
    return dict(word=w, middle=middle, start=x, witnessed_time=t, palindrome=y,
                minimum_proved=(w in SLOW if t == 47 else t == 46 and w in lower()[1]))


def read_node(line, nodes, limit):
    """A unary node assumes high carry zero. Its parent must force this."""
    w, n, *fields = line.split()
    t, q = int(n), dd.decode(w)
    ids = tuple(map(int, fields))
    check(q and q[0] and 1 <= t <= limit and
          all(0 <= i < len(nodes) for i in ids), "malformed proof node")
    if len(ids) in (1, 2):
        for i, (same, y, lock) in zip(ids, dd.edges(q)[:len(ids)], strict=True):
            part, steps, children = nodes[i]
            if len(children) == 1:
                check(lock == 0 and y == part, "unjustified carry restriction")
            check(not same and y.startswith(part) and steps == t-1,
                  "incorrect carry or time")
    else:
        check(len(ids) == 19, "missing sum branch")
        for a, i in enumerate(ids):
            check(nodes[i][:2] == (q+bytes([a]), t) and len(nodes[i][2]) != 1,
                  "wrong extension")
    nodes.append((q, t, ids))


def lean_node(nodes, j):
    q, t, ids = nodes[j]
    a = dd.leanword(q)
    refs = " ".join(f"b{i}" if i else "done" for i in ids)
    lock = "true" if len(ids) == 1 else "false"
    if len(ids) == 1:
        refs += " done"
    if len(ids) in (1, 2):
        term = f"fork (n := {t-1}) {refs} (by decide +kernel)"
    else:
        term = f"split (fan (P := fun i => Safe ({a} ++ [i]) false {t})\n  {refs})"
    return f"theorem b{j} : Safe {a} {lock} {t} := {term}"


def read_tree(lines):
    """Nodes are numbered from one. Node zero proves zero safe steps."""
    nodes = [(b"", 0, ())]
    roots = {}
    for line in lines:
        if line.startswith("! "):
            _, w, ref, middle = line.split()
            q = dd.decode(w)
            i = int(ref)
            check(len(q) == 7 and q[0] and w not in roots and w not in SLOW and
                  0 < i < len(nodes) and nodes[i][:2] == (q, 45) and len(nodes[i][2]) != 1,
                  "bad lower root")
            check(time(q, middle, 46) == 46, "bad upper witness")
            roots[w] = i, middle
            continue
        check(not roots, "node after a root")
        read_node(line, nodes, 45)
    check(roots and list(roots) == sorted(roots), "missing or disordered roots")
    return nodes, roots


def lower():
    with lzma.open(LOWER, "rt", encoding="ascii") as src:
        return read_tree(src)


def lean_tree(nodes, roots, size=2400):
    """Rebuild Lean proofs from the small text certificate in separate modules."""
    parent = "DecimalFortySeven"
    for left in range(1, len(nodes), size):
        end = min(left+size, len(nodes))
        name = "DecimalFortySix"+str(left//size)
        body = [f"import {parent}", "namespace DecimalDelay.Seven",
                "set_option maxHeartbeats 8000000", ""]
        for j in range(left, end):
            body.append(lean_node(nodes, j))
        if end == len(nodes):
            for w, (ref, middle) in roots.items():
                q = dd.decode(w)
                x = dd.example(q, middle)
                body.append(f"\ntheorem hit{w} : Exact {dd.leanword(q)} {x} 46 :=\n"
                            f"  certify b{ref} (by decide +kernel)")
        body.extend(["", "end DecimalDelay.Seven", ""])
        yield name, "\n".join(body)
        parent = name


def proof46(folder, write):
    from scripts import proof_replay as pr
    nodes, roots = lower()
    k = pr.replay.Kernels(folder)
    files = {}
    for name, text in lean_tree(nodes, roots):
        path = folder/(name+".lean")
        path.write_text(text)
        files[path.name] = pr.replay.digest(path)
        print("Compiling", name, flush=True)
        k.compile(name)
    data = pr.verify_export(k, name, ["DecimalDelay.Seven.hit"+w for w in roots])
    data["sources"] = files
    data["base"] = pr.replay.digest(PROOF)
    data["certificate"] = pr.replay.digest(LOWER)
    store(ROOT/"results/decimal_seven_pairs_46_lean.json", data, write)
    print("Replayed", data["declarations_checked"], "declarations.")


def compact_counts():
    """Check encoding and count the zeros in every block without expanding it."""
    totals = []
    omitted = 0
    for i, raw, _ in jobs(False):
        key, short = parse_line(i, raw)
        check(len(bytes.fromhex(key)) == 32, "bad checksum")
        data = list(map(int, short.split()))
        check(len(data) <= BLOCK and all(not v or LIMIT < v <= 11*(1+19+19**2+19**3)
                                        for v in data), "invalid long code")
        totals.append(data.count(0))
        omitted += BLOCK-len(data)
    return totals, omitted


def nonzero(a):
    return dd.counts({k: v for k, v in a.items() if v})


def upper(holes=None):
    count, omitted = compact_counts()
    positions, times, widths = [], Counter(), Counter()
    late = {}
    per_block = [0]*COUNT
    for v, t, middle in rows():
        width = check_middle(v, t, middle)
        positions.append(v)
        per_block[(v-FIRST)//BLOCK] += 1
        times[t] += 1
        widths[width] += 1
        if t > 45:
            late[dd.encode(digits(v, 7))] = t
    check(count == per_block, "hole counts by block")
    if holes is not None:
        check(positions == holes, "the two witness streams do not partition the words")
    nodes, roots = lower()
    expected = {w: 46 for w in roots}
    expected.update({w: 47 for w in SLOW})
    check(late == expected, "wrong high-delay classes")
    short = shortest()
    cases = {}
    for w, (_, m) in roots.items():
        start, end = dd.witness(dd.decode(w), m, 46)
        cases[w] = dict(middle=m, example=start, palindrome=end)
    return dict(words=STOP-FIRST, blocks=COUNT, block_size=BLOCK,
                quick=dd.db.digest(QUICK), exceptions=dd.db.digest(TABLE), certificate=dd.db.digest(LOWER),
                first_638=omitted, short_witnesses=STOP-FIRST-len(positions),
                exception_count=len(positions), exception_times=nonzero(times),
                exception_widths=nonzero(widths), maximum=47, slowest=list(SLOW),
                shortest=short, shortest_starts=sum(w["count"] for w in short),
                runner_up=len(roots), lower_nodes=len(nodes)-1,
                splits=sum(len(ids) == 19 for _, _, ids in nodes),
                locked=sum(len(ids) == 1 for _, _, ids in nodes), step46=cases)


def summary(result):
    times, widths, holes, digest_all, checksums = result
    info = upper(holes)
    times.update({int(t): c for t, c in info["exception_times"].items()})
    widths.update({int(t): c for t, c in info["exception_widths"].items()})
    check(sum(times.values()) == sum(widths.values()) == STOP-FIRST and
          times[47] == len(SLOW) and times[46] == info["runner_up"], "incomplete count")
    return dict(info, witness_times=nonzero(times), witness_widths=nonzero(widths),
                audit_sha256=digest_all, block_sha256=checksums)


def verify_part(index, full):
    a, b = interval(index)
    job = next(job for job in jobs(full) if job[0] == index)
    data = block(job)
    _, _, miss = parse(a, b, data)
    check(digest(data) == json.loads(REPORT.read_text())["block_sha256"][index],
          "different ordinary replay")
    seen = []
    for v, t, m in rows():
        if v >= b:
            break
        if a <= v:
            check_middle(v, t, m)
            seen.append(v)
    check(miss == seen, "different missing words")
    print("Checked", BLOCK, "witnesses in block", index, "including", len(miss), "exceptions.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--lean", action="store_true", help="replay the two lower certificates")
    mode.add_argument("--lookup", metavar="WORD", help="seven sums, alphabet 0..9, A..I")
    mode.add_argument("--part", type=int, help="replay one block, numbered 0..1082")
    mode.add_argument("--verify", action="store_true", help="expand and check all short witnesses")
    p.add_argument("--full", action="store_true", help="repeat the full depth-three search")
    p.add_argument("--jobs", type=int, default=1, help="number of concurrent native blocks")
    p.add_argument("--write", action="store_true", help="replace the checked report")
    args = p.parse_args()
    if args.full and (args.lean or args.lookup is not None):
        p.error("--full needs the census or --part")
    if args.write and (args.part is not None or args.lookup is not None):
        p.error("a partial run cannot replace a report")
    if args.lookup is not None:
        print(json.dumps(lookup(args.lookup), indent=2))
        return
    if args.part is not None:
        verify_part(args.part, args.full)
        return
    if args.lean:
        with TemporaryDirectory() as tmp:
            proof(Path(tmp), args.write)
            proof46(Path(tmp), args.write)
        return
    if args.verify or args.full or args.write:
        data = summary(verify_short(args.jobs, args.full))
        store(REPORT, data, args.write)
        print("Checked all", data["words"], "words.")
    else:
        data = upper()
        saved = json.loads(REPORT.read_text())
        check(all(saved[k] == v for k, v in data.items()), "different table or statistics")
        print("Checked the archives, lower certificates for 46 and",
              data["exception_count"], "exception witnesses. Use --verify for the full census.")
    print("Step 46:", data["runner_up"], "words. Step 47:", *SLOW)


if __name__ == "__main__":
    main()
