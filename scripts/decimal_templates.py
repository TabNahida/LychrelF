"""Outer digit cycles and the five possible starts of an interior palindrome."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_compass as cp, decimal_dawn as dawn, decimal_periods as periods  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_templates.json"
ALPHABET = "0123456789ABCDEFGHI"
W4, W9, W11, W14 = "0001", "000100011", "00001110001", "00100101010101"
CYCLES = {
    "01": ["8C9 H50 8D5 H6B 8E8 H8H 8GG HDE"],
    W4: ["15AA 2B11 5233 A466 15AC 2B16 523C A475 15BC 2B36 527C A4F4"],
    "0000111": ["1355 26AB 4D13 9637 IC6E 9C9B A232"],
    W9: ["16B7 2D2F 566B ACD3 1477 28EE 4H9A 9F01 A561",
         "16A7 2D0F 562B AC52 1487 28GF 4HDB 9F83 A5EB"],
    "001010101": ["455A 8AB1 H133 8946 GI8D 7GHC FDG5 6ABC D146"],
    W11: ["1377 26EE 4D9A 9701 IE02 9E52 A4A7 1558 2AAH 512F A25B"],
    "00010010111": ["19C7 394G 6I9C DH06 4C86 94HC I9F6 996C IID5 9ID9 A8D3",
                   "19DB 3974 6IE8 DH9I 4C89 94I9 I9G9 9977 IIEE 9IEA A8E6"],
    "000100100011": ["18B9 2H30 5E70 B8F1 2AE7 519F A39B 14D1 2964 4IC8 9H5I A7DE",
                     "18EB 2H93 5E98 B89H 2AI7 51HG A3FD 149A 2991 4II2 9HH5 A7GD"],
    W14: ["3597 6AIE D1IA 45AA 8B11 H233 8A56 H0BD 8826 GG4C 7EB7 F93F 65D9 CB70"],
}
# Block, displayed sums, proof depth, left margin, right margin.
PLANS = [
    ("01", 3, 3, 15, 24),
    (W4, 2, 5, 10, 36),
    ("0000111", 4, 16, 60, 304),
    (W9, 3, 11, 151, 88),
    (W9, 4, 13, 155, 117),
    ("001010101", 4, 8, 99, 68),
    (W11, 4, 14, 22, 361),
    ("00010010111", 4, 10, 29, 74),
    ("000100100011", 4, 19, 283, 280),
    (W14, 4, 8, 58, 63),
    (W4, 4, 14, 200, 367),
]
# A marked addition at time 0, with 118 earlier and 236 later steps.
# At column j keep the interval [-l,r) of additions. Shrinking loses constraints.
SHAPES = [
    (W4, 2, "52333", 14, [(7, 118, 235), (8, 118, 224), (9, 115, 214),
                          (10, 114, 192), (11, 86, 130), (12, 78, 102), (13, 70, 59)]),
    (W9, 4, "1477", 11, [(8, 118, 230), (9, 117, 218), (10, 112, 197)]),
    (W11, 3, "970155", 11, [(8, 118, 230), (9, 118, 220), (10, 117, 209)]),
    (W14, 0, "3597894", 9, []),
    (W14, 8, "882676", 9, []),
]


def shape(word, phase, prefix, depth, changes, threads):
    check(word[phase] == "0" and prefix.isdigit() and len(prefix) <= depth, "flat shape")
    k = len(prefix)
    request = [word, "1", f"{phase} 1", f"-118 237 {depth} {k}"]
    spans = {i: (l, r) for i, l, r in changes}
    spans[depth] = (0, 1)
    l, r = 118, 237
    for j in range(1, depth+1):
        l, r = spans.get(j, (l, r))
        request.append(f"{-l} {r}")
    text = "\n".join(request)+"\n"
    a, b = [periods.native(tool, "shape", stdin=text, threads=threads)
            for tool in ("decimal_exclusion", "audit_decimal_periods")]
    steps, last = a.splitlines()[:-1], a.splitlines()[-1]
    check(len(steps) == depth and last == f"keep {k} 1 {prefix} {prefix}", "shape projection")
    compare = []
    for i, line in enumerate(steps, 1):
        pos, col, x, y, n, _, nv, _ = line.split()
        check((int(pos), int(col)) == (phase, i) and f"{x} {y}" == request[i+3], "window position")
        compare.append(f"{pos} {col} {n} {nv}")
    check(b.splitlines() == compare+[last], "shape audit")
    return dict(word=word, phase=phase, head=prefix, depth=depth,
                final_count=int(steps[-1].split()[4]), trace_sha256=periods.digest(b))


def pack(label):
    return int(label, 19)


def labels(word, k):
    table = {}
    for text in CYCLES[word]:
        seq = [s[:k] for s in text.split()]
        check(all(len(s) == k for s in seq) and len(seq)%len(word) == 0, "cycle dimensions")
        for j, (s, dest) in enumerate(zip(seq, seq[1:]+seq[:1], strict=True)):
            key = (j%len(word), pack(s))
            check(table.setdefault(key, dest) == dest, "ambiguous next prefix")
    return table


def projected(word, k, depth, l, r):
    """Pass a transient score certificate to a second, ordinary-carry reader."""
    src, audit = [periods.BIN/tool for tool in periods.ENGINES]
    with TemporaryDirectory() as folder:
        cert = Path(folder)/"scores"
        with cert.open("wb") as out:
            subprocess.run([src, "scores", word, str(depth)], stdout=out, check=True)
        with cert.open("rb") as f:
            text = subprocess.check_output([audit, "scores", word, *map(str, (k, depth, l, r))],
                                           text=True, stdin=f)
        size = cert.stat().st_size
    key, *rows = text.splitlines()
    nodes, transitions, survivors = map(int, key.split())
    check(size == 4*nodes and nodes > 0 and survivors > 0, "score count")
    entries = [list(map(int, line.split())) for line in rows]
    return dict(word=word, k=k, depth=depth, left=l, right=r, scores=nodes,
                transitions=transitions, survivors=survivors, entries=entries)


def before_mark():
    """Only the time history up to the source of a possible visit is needed."""
    out = [periods.native(tool, "prefixes", W4, 4, 14, "before") for tool in periods.ENGINES]
    head, *rows = out[0].splitlines()
    check(rows == out[1].splitlines()[1:], "reverse closure differs")
    size = int(head.split()[0])
    check(size == int(out[1].split()[0]), "full vertices")
    return dict(survivors=size, entries=[list(map(int, line.split())) for line in rows])


def verify_history(data, full):
    """Every interior leaf at these margins must reach the final graph."""
    check(sum(n for _, _, n in full["entries"]) == full["survivors"] == data["survivors"],
          "not all leaves are final")
    arcs, sources, hits = {}, {}, set()
    for t, key, dest, n in data["entries"]:
        u = t, key
        check(n > 0, "empty history class")
        if dest == 1:
            hits.add(u)
        elif not dest:
            sources[u] = n
        else:
            check(u not in arcs, "history forks")
            arcs[u] = dest-2
    want = labels(W4, 4)
    check(set(sources) == set(want) and arcs == {u: pack(d) for u, d in want.items()},
          "times before a mark")
    check(hits == {(2, pack("5233"))}, "mark class")


def verify_labels(plan, data):
    w, k, d, l, r = plan
    check([data[x] for x in ("word", "k", "depth", "left", "right")] == list(plan), "plan")
    keys = {(t, q) for t, q, _ in data["entries"]}
    check(len(keys) == len(data["entries"]) and all(n > 0 for _, _, n in data["entries"]),
          "repeated prefix")
    want = labels(w, k)
    if (w, k) == (W4, 4):
        check(set(want) <= keys, "lost history")
    else:
        check(set(want) == keys, "unexpected possible prefixes")
    # Apply both high carries. Keep only the prescribed growth bit and
    # successors in the next phase. No time-dependent choice of cycle remains.
    out = set()
    for line in CYCLES[w]:
        for t, x in enumerate(line.split()):
            key = t%len(w), pack(x[:k])
            q = [ALPHABET.index(c) for c in x[:k]]
            dest = set()
            for bit in (0, 1):
                g, different, y = dawn.evaluate(q, bit)
                s = "".join(ALPHABET[n] for n in y)
                if g == int(w[key[0]]) and ((t+1)%len(w), pack(s)) in want:
                    dest.add(s)
                    if not different:
                        out.add(key[0])
            check(dest == {want[key]}, "possible cycle switch")
    return out


def literal_cycle(word, text, decoded):
    """A pair of consecutive sum labels fixes the actual outer digits after a step."""
    seq = text.split()
    rows = []
    for t, (s, key) in enumerate(zip(seq, seq[1:]+seq[:1], strict=True)):
        a = [ALPHABET.index(c) for c in s]
        phase = t%len(word)
        check(decoded[cp.pack(a)] == (word, phase), "triple decoder disagrees")
        carry = 0
        hi = lo = ""
        for c, d in zip(a, key, strict=True):
            carry, l = divmod(c+carry, 10)
            h = ALPHABET.index(d)-l
            check(0 <= h <= 9, "output digit")
            hi += str(h)
            lo = str(l)+lo
        rows.append([s, hi, lo])
    return rows


def sample(seed, cycle, steps, terms):
    """Count matched inputs from time zero, and separately count matched additions."""
    y = seed
    matches = visits = 0
    bits = ""
    for t in range(steps+1):
        x = str(y)
        q = "".join(ALPHABET[int(x[j])+int(x[-1-j])] for j in range(4))
        if q == cycle[t%9] and matches == t:
            matches += 1
        visits += x == x[::-1]
        y += int(x[::-1])
        bits += str(len(str(y))-len(x))
    expected = (W9*(steps//9+1))[:steps+1]
    check(bits[:-1] == expected[:-1] and bits[-1] != expected[-1], "wrong first growth break")
    check(not visits and matches == terms and matches > steps-117, "integer comparison")
    return dict(start=str(seed), growth_steps=steps, matching_inputs=terms, visits=visits)


def examples():
    a = 169789999979992644899999220457999935643829979999999989038192985699530007010000900495635606700000001773000000127490000022604446300200
    b = 16975994999519647959999999928988579949992999993999999999961097439998494003360000000423310849201660805070440000300666588420000070001100200100
    x, y = CYCLES[W9]
    return [sample(a, x.split(), 395, 371), sample(b, y.split(), 440, 412)]


def inspect(scores, history, shapes):
    check(len(PLANS) == len(scores) and len(SHAPES) == len(shapes), "missing test")
    short = json.loads(periods.REPORT.read_text())["short"]
    check(list(CYCLES) == short["remaining_words"] and (short["left"], short["right"]) == (118, 236),
          "census alignment")
    for plan, data in zip(PLANS, scores, strict=True):
        eq = verify_labels(plan, data)
        if plan[0] == W14:
            check(set(eq) == {0, 8} and plan[3] <= 118 and plan[4] <= 236, "period 14")
    verify_history(history, scores[-1])
    targets = set(short["possible_phases"].items()) | {(W14, 0), (W14, 8)}
    check({(w, t) for w, t, *_ in SHAPES} == targets, "uncovered mark")
    for (w, p, prefix, d, _), row in zip(SHAPES, shapes, strict=True):
        check([row[k] for k in ("word", "phase", "head", "depth")] == [w, p, prefix, d],
              "shape trace")
    check(len({row["head"][0] for row in shapes}) == 5, "ambiguous first digit")
    pos, _ = cp.positions()
    decoded = {cp.pack(q): pos[i] for i, *q in json.loads(cp.REPORT.read_text())["entries"]}
    cycles = {w: [literal_cycle(w, line, decoded) for line in lines] for w, lines in CYCLES.items()}
    check(all(any(ALPHABET.index(c)%2 for c in q) for q in CYCLES[W9][1].split()), "odd sum")
    return dict(cycles=cycles, examples=examples(), samples=samples(),
                certificates=scores, before=history, shapes=shapes)


def calculate(threads):
    data = []
    for plan in PLANS:
        print("Checking", plan, flush=True)
        data.append(projected(*plan))
        verify_labels(plan, data[-1])
    return inspect(data, before_mark(), [shape(*s, threads) for s in SHAPES])


def palette():
    """Give every column in all twelve cycles its own name, from 0 to 124."""
    names, successors, gains = [], [], []
    for word, lines in CYCLES.items():
        for line in lines:
            seq = line.split()
            base = len(names)
            for i, x in enumerate(seq):
                names.append(x)
                successors.append(base+(i+1)%len(seq))
                gains.append(int(word[i%len(word)]))
    check(len(names) == len(set(names)) == 125, "labels")
    return names, successors, gains


def lookup():
    """Find offsets into a small array. Every candidate is checked against the digits."""
    names, _, _ = palette()
    groups = [[] for _ in range(128)]
    for i, label in enumerate(names):
        for u in (range(19) if i < 8 else [0]):
            value = pack(label+ALPHABET[u] if i < 8 else label)
            groups[value%128].append((value//128, i))
    offsets, addr = [0]*128, [125]*512
    for j in sorted(range(128), key=lambda k: -len(groups[k])):
        for z in range(512):
            ids = [(y+z)%512 for y, _ in groups[j]]
            if len(set(ids)) == len(ids) and all(addr[k] == 125 for k in ids):
                offsets[j] = z
                for k, (_, i) in zip(ids, groups[j], strict=True):
                    addr[k] = i
                break
        else:
            raise ValueError("collision")
    return offsets, addr


def source():
    names, successors, gains = palette()
    offsets, addr = lookup()

    def vector(name, values, width):
        check(all(0 <= a < 2**width for a in values), "field width")
        h = sum(a << (width*i) for i, a in enumerate(values))
        return f'def {name} (i : Nat) := ((bigHex% "{h:x}") >>> ({width}*i)) % {2**width}\n'

    return ("import HexLiteral\n\n-- Generated by scripts/decimal_templates.py.\n"
            "namespace DecimalRead.Template\n\n"
            + "\n".join(f"-- {i:3}  {s}" for i, s in enumerate(names))+"\n\n"
            + vector("letter", [pack(s.ljust(4, "0")) for s in names], 17)
            + vector("advance", successors, 7)
            + vector("gainBit", gains, 1)
            + vector("offset", offsets, 9)
            + vector("hint", addr, 7)
            + "\nend DecimalRead.Template\n")


PROOF = ROOT/"results/decimal_templates_lean.json"
SOURCE = ROOT/"formal/TemplateTable.lean"
KEYS = tuple("DecimalRead.Template."+name for name in (
    "certificate", "certainty", "noHit", "five_sharp", "six_sharp", "seven_sharp",
    "jump", "sharp", "repeatEnds", "walk", "growth", "tail", "single",
    "matched", "literal", "eligible", "route", "terminal",
))


def kernel(folder, write):
    from scripts import proof_replay as pr
    modules = dawn.MODULES[:dawn.MODULES.index("HexLiteral")+1] + (
        "TemplateTable", "TemplateStep", "TemplateCheck", "TemplateRun", "TemplateCases",
        "TemplateScore", "TemplateSampling",
    )
    data = pr.verify(folder, modules, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in modules}
    store(PROOF, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def samples():
    """Independent of the hash. Use an ordinary dictionary and decimal addition."""
    names, nxt, gains = palette()
    tags = {}
    for i, s in enumerate(names):
        for r in range(19 if i < 8 else 1):
            q = s+ALPHABET[r] if i < 8 else s
            key = tuple(ALPHABET.index(c) for c in q)
            check(key not in tags, "overlapping names")
            tags[key] = i
    safe = set(range(8)) | set(range(36, 54))
    candidates = set()
    for p, i in tags.items():
        states = {(p, True, True, True)}
        k = i
        for n in range(1, 8 if i in safe else 3):
            new = set()
            for u, bits, clear, full in states:
                for carry in (0, 1):
                    g, miss, v = dawn.evaluate(u, carry)
                    q = tuple(v)
                    law = bits and g == gains[k]
                    clean = clear and miss
                    exact = full and q in tags
                    if q in tags:
                        check(tags[q] == nxt[k] and law, "incorrect prediction")
                        if n == 1 and not clean:
                            candidates.add(i)
                        if i in safe:
                            check(n > 6 or clean, "early alignment")
                            check(n > 5 or exact, "unobserved loss")
                        else:
                            check(exact, "gap of two")
                    new.add((q, law, clean, exact))
            k, states = nxt[k], new
    check(candidates == {10, 23, 31, 54, 57, 77, 83, 95, 107, 111, 119}, "marked labels")

    def example(x, steps):
        start, labels, hits = x, [], []
        for n in range(steps+1):
            s = str(x)
            label = tags.get(tuple(int(s[k])+int(s[-1-k]) for k in range(4)))
            labels.append(names[label] if label is not None else None)
            if s == s[::-1]:
                hits.append(n)
            if n != steps:
                x += int(s[::-1])
        i = names.index(labels[0])
        for _ in range(steps):
            i = nxt[i]
        return dict(start=start, digits=s, labels=labels, prediction=names[i], hits=hits)

    a, b, c, d = [example(*s) for s in [(12001191, 3), (100299264, 6),
                                           (100119553, 7), (130080997, 8)]]
    check(a["labels"] == ["2B11", None, None, "15AA"] and a["prediction"] == "15AC",
          "two-step sharpness")
    check(b["labels"][1] is None and b["labels"][-1] == b["prediction"] == "A5EB",
          "five-step sharpness")
    check(c["hits"] == [4] and c["labels"][-1] == c["prediction"] == "6ABC",
          "six-step sharpness")
    check(d["labels"][-1] == "8A56" and d["prediction"] == "8C9", "seven-step sharpness")
    return dict(labels=len(names), quadruples=len(tags), safe=len(safe),
                possible_marks=[names[i] for i in sorted(candidates)], sharp=[a, b, c, d])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="rebuild and replay both kernels")
    parser.add_argument("--search", action="store_true", help="recompute the large finite graphs")
    parser.add_argument("--threads", type=int, default=2, help="threads for the signed windows")
    parser.add_argument("--write", action="store_true", help="replace the checked results")
    args = parser.parse_args()
    check(1 <= args.threads <= 64 and (not args.write or args.lean), "check options")
    content = source()
    if args.write:
        SOURCE.write_text(content)
    check(SOURCE.read_text() == content, "Lean palette")
    if args.search:
        result = calculate(args.threads)
    else:
        d = json.loads(REPORT.read_text())
        result = inspect(d["certificates"], d["before"], d["shapes"])
    if args.lean:
        with TemporaryDirectory() as folder:
            kernel(Path(folder), args.write)
    store(REPORT, result, args.write and args.search)
    print("Recomputed" if args.search else "Read summaries of", len(PLANS),
          "score graphs and", len(SHAPES), "palindrome prefixes.")


if __name__ == "__main__":
    main()
