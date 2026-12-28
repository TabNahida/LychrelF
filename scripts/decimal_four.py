"""A palindrome shared by four consecutive 62-step decimal end matches.

Default mode checks the saved search output and all witnesses. Native mode
repeats the CPU part. Search mode also regenerates the dual CUDA frontiers
and compares the two complete middle searches.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_sightings as d, decimal_palindrome as dp  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REPORT = ROOT/"results/decimal_62.json"
WIDTHS = ROOT/"results/decimal_62_widths.txt"
DATA = ROOT/"results/decimal_62.txt"
PROOF = ROOT/"results/decimal_62_lean.json"
LEAN = ROOT/"formal/DecimalReturn62Table.lean"
MARKED = "00100010010100010000111000100011000010101001011000010101001010"
HALF = "1771014489310167588324310463564431004"
DIST = {(99, 52): 184, (100, 53): 336, (100, 54): 208, (100, 55): 138}


def scan_one(p, folder, cache_dir):
    cap = 25165824 if p == 64 else 16777216
    runs = []
    for direction in range(2):
        print("CUDA", p, "inverse" if direction else "forward", flush=True)
        args = (str(p), "27", str(direction), str(cap))
        data = d.native(folder/"cuda_even", args, "", cache_dir)
        lines = data.splitlines()
        lines = sorted(s for s in lines if s.startswith("F "))+[
            s for s in lines if not s.startswith("F ")]
        d.parse(lines, p)
        runs.append(lines)
    check(runs[0] == runs[1], "different marked frontiers")
    return "\n".join(runs[0])+"\n"


def spin(v, i):
    return v[i:]+v[:i]


def trace_entry(s, h, data):
    *front, opened, sizes, last = data.splitlines()
    check(opened.startswith("O ") and sizes.startswith("L ") and last.startswith("D "), "trace format")
    single, walk = map(int, opened.split()[1:])
    layers = list(map(int, sizes.split()[1:]))
    count, work = map(int, last.split()[1:])
    check(len(layers) == h+1 and layers[0] == 1 and len(front) == count
          and work > 0 and single >= count and walk >= single, "trace counts")
    seen = set()
    paths = []
    for line in front:
        tag, w, half, eq, rotates = line.split()
        check(tag == "F" and len(s) == len(w) and eq in ("0", "1") and
              len(half) == h and half.isascii() and half.isdigit() and half[0] != "0" and
              0 < int(rotates) < 1 << len(s), "marked trace")
        check((w, half) not in seen, "duplicate path")
        seen.add((w, half))
        paths.append([w, half, int(eq), int(rotates)])
    return dict(bits=s, depth=h, layers=layers, visits=work, once=single, checks=walk, paths=paths)


def marked_cases(traces):
    found = []
    for record in traces:
        s = record["bits"]
        h = record["depth"]
        for w, half, equal, positions in record["paths"]:
            row = d.e.encode(s, w)
            for i in d.bits(positions):
                v = spin(row, i)
                check(d.allowed(v, False, 2), "missing open continuation")
                # An all-even mark at depth 38 would already violate the bound.
                check(h == 37 and len(s) == 62, "extra pair or spacing")
                for j in ([len(s)-i] if i else [0, len(s)]):
                    if (j == 0 or equal) and d.opened(v, j, 2):
                        a, b = d.label(v)
                        found.append((a, b, j, half))
    check(len(found) == len(set(found)), "repeated candidate")
    return sorted(found)


def coverage(data):
    it = iter(data.splitlines())
    records = []
    for period in range(61, 65):
        group = []
        for line in it:
            group.append(line)
            if line.startswith("D "):
                break
        paths, record = d.parse(group, period)
        marked = {spin(d.label(v)[0], i) for v, m in paths for i in d.bits(m)}
        record["marked"] = sorted(marked)
        records.append(record)
    check(next(it, None) is None and not records[0]["marked"] and
          records[1]["marked"] == [MARKED], "frontier groups")
    return records


def trace(records, folder, saved, cache_dir):
    # A closed row survives at every time origin, even after rotation.
    # Only the lookahead after the LAST closed row must try all origins.
    traces = []
    for record in records:
        for s in record["marked"]:
            for h in ([37, 38] if len(s) == 62 else [37]):
                if folder:
                    data = d.native(folder/"decimal_marked", (), f"{s} {h} 0\n", cache_dir)
                    info = trace_entry(s, h, data)
                else:
                    info = saved["traces"][len(traces)]
                    check(info["bits"] == s and info["depth"] == h and
                          len(info["layers"]) == h+1, "trace key")
                traces.append(info)
    candidates = marked_cases(traces)
    check(len(candidates) == 244, "marked candidates")
    return traces, candidates


def prefixes(text, count, length):
    batches, current = [], []
    for line in text.splitlines():
        tag, *items = line.split()
        if tag == "F":
            word, = items
            check(len(word) == length and all("a" <= t <= "s" for t in word), "sum prefix")
            current.append(word)
            continue
        idx, m, found, work = map(int, items)
        check(tag == "D" and idx == len(batches) and len(current) == m and
              current == sorted(set(current)) and 0 <= found < 2**19 and
              bool(m) == bool(found) and work >= 0, "prefix census")
        batches.append((current, list(d.bits(found))))
        current = []
    check(not current and len(batches) == count, "prefix batch")
    return batches


def extend(candidates, length, folder, cache_dir):
    request = "".join(f"{s} {w} {j}\n" for s, w, j, _ in candidates)
    data = []
    for rev in range(2):
        text = d.native(folder/"decimal_prefix", (str(length), str(rev)), request, cache_dir)
        data.append(prefixes(text, len(candidates), length+3*rev))
    result, lists = [], []
    for i, ((a, end), (b, back)) in enumerate(zip(*data, strict=True)):
        check(a == sorted({v[:length] for v in b}) and end == back, "dual open rows")
        if a:
            result.append(dict(index=i, heads=a, first_different_from_9=end, count=len(b),
                               sha256=sha256("".join(b).encode()).hexdigest()))
            lists.append(b)
    return result, lists


def select(candidates, folder, saved, cache_dir):
    if folder:
        shortlist, _ = extend(candidates, 5, folder, cache_dir)
    else:
        shortlist = saved["shortlist"]
    cases = [candidates[q["index"]] for q in shortlist]
    check(len(cases) == 4 and {a[2] for a in cases} == {52, 53, 54, 55} and
          len({a[0] for a in cases}) == 4 and all(a[3] == HALF for a in cases), "exceptional cases")
    if folder:
        long, lists = extend(cases, 8, folder, cache_dir)
    else:
        long, lists = saved["extended"], None
    check([q["index"] for q in long] == list(range(4)), "four surviving cuts")
    check([sum(len(q["heads"]) for q in group) for group in (shortlist, long)] == [54, 1264]
          and sum(r["count"] for r in long) == 273842, "prefix totals")
    # Outputs of the second pass constrain both the extra input sums
    # and the carries beyond the return. At time 53 the high offset
    # is determined by the 37th sum itself (zero, with growth).
    last = {52: [0, 1], 53: [0, 1], 54: [10, 18], 55: [4]}
    result, pairs = [], []
    for (s, w, j, h), start, extra in zip(cases, shortlist, long, strict=True):
        check(spin(s, j) == MARKED and extra["first_different_from_9"] == last[j] and
              set(start["heads"]) == {v[:5] for v in extra["heads"]}, "return carries")
        cut = dp.unpack(s, w)
        a, b = dp.outer(s, cut, h, j)
        check((dp.sums(a, b)[-1], int(s[0]), cut[0][0]) ==
              {52: (4, 0, -1), 53: (0, 1, 0), 54: (9, 0, -1), 55: (9, 0, 0)}[j],
              "last pair and offset")
        result.append((s, w, j))
        pairs.append((a, b))
    return result, pairs, shortlist, long, lists


def crossing(cases, lists):
    """Each batch fixes min(11, floor(width/2)) disjoint pairs."""
    for n in range(27):
        k = min(11, n//2)
        for i, ((s, w, j), words) in enumerate(zip(cases, lists, strict=True)):
            heads = [""] if not k else sorted({v[:k] for v in words})
            line = f"{s} {w} {j} {n} {k} {len(heads)}\n"
            if k:
                line += " ".join(heads)+"\n"
            yield i, n, k, heads, line


def decode_id(u, n, k, heads):
    index, u = divmod(u, d.trials(1, n-2*k))
    word = heads[index]
    while len(word) < n//2:
        u, q = divmod(u, 19)
        word += chr(97+q)
    if n % 2:
        word += chr(97+2*u)
    return word or "-"


def middle(cases, lists, folder, cuda, cache_dir):
    batches = list(crossing(cases, lists))
    request = "".join(record[-1] for record in batches)
    raw = d.native(folder/"decimal_center", (), request, cache_dir)
    gpu = None
    if cuda:
        gpu = d.native(folder/"cuda_middle", ("--prefix",), request, cache_dir).splitlines()
        check(len(gpu) == len(batches), "GPU record count")
    trials, hits = [], []
    for z, (batch, line) in enumerate(zip(batches, raw.splitlines(), strict=True)):
        i, n, k, heads, _ = batch
        size = d.trials(1, n-2*k)*len(heads)
        width, total, h, *words = line.split()
        check(int(width) == n and int(total) == size and int(h) == len(words)
              and words == sorted(set(words)), "CPU record")
        if gpu is not None:
            a, b, m, *ids = map(int, gpu[z].split())
            check((a, b, m) == (n, size, len(words)) and all(0 <= t < size for t in ids)
                  and words == sorted(decode_id(t, n, k, heads) for t in ids), "GPU record")
        if words:
            hits.append([i, n, words])
        trials.append(size)
    return trials, hits


def shifted(x, j):
    """Check every shifted match and the exact loss at the next step."""
    seq = dp.iterate(x, 62+j-51)
    check([i for i, v in enumerate(seq[:63]) if v == v[::-1]] == [j], "marked palindrome")
    for i in range(j-51):
        a, b = seq[i], seq[i+62]
        check(a[:37] == b[:37] and a[-37:] == b[-37:] and len(b) == len(a)+22,
              "four adjacent matches")
    a, b = seq[j-51], seq[-1]
    check(a[:36] == b[:36] and a[-37:] == b[-37:] and int(a[36]) == int(b[36])+1,
          "last digit loss")
    return seq


def counts(cases, outside, extended, trials, hits):
    check(len(trials) == 108 and all(v > 0 for v in trials) and sum(trials) == 159588501,
          "trial census")
    total = d.population(cases, outside, hits, 37, 62, DIST)
    for index, n, words in hits:
        j = cases[index][2]
        allowed = set(extended[index]["heads"])
        a, b = outside[index]
        tracks = []
        for word in words:
            check(word[:8] in allowed, "unexpected prefix")
            q, _ = d.decode(word, j, n)
            left, right, _ = dp.least_and_count(q[:n//2], False)
            x = a+left+(str(q[-1]//2) if n % 2 else "")+right+b
            tracks.append(shifted(x, j))
        field = next(g for g in total[n-25]["by_mark"] if g["mark"] == j)
        field["distinct_at_steps_1_to_4"] = [len({v[t] for v in tracks}) for t in range(1, 5)]
        field["distinct_palindromes"] = len({v[j] for v in tracks})
    check(total[0]["by_mark"][0]["distinct_at_steps_1_to_4"] == [184, 84, 1, 1],
          "common third image")
    return total


def examples():
    for n, line in zip(range(99, 223), WIDTHS.read_text().splitlines(), strict=True):
        size, time, x = line.split()
        j = 52 if n == 99 else 55
        check(int(size) == n and int(time) == j and len(x) == n and x[0] != "0" and
              x.isascii() and x.isdigit(), "width table")
        seq = shifted(x, j)
        word = "".join(str(len(v)-len(u)) for u, v in zip(seq[:62], seq[1:]))
        check(spin(word, j) == MARKED and seq[j][:37] == HALF, "example phase")
        yield n, j, x, seq


def witness(n, j):
    if j == 52 and n == 99:
        return next(examples())[2]
    if not (52 <= j <= 55 and n >= 100+(j == 52)):
        raise ValueError("no example at this width and palindrome time")
    target = n-(j == 52)
    base = target if target <= 222 else 100
    x = next(x for m, _, x, _ in examples() if m == base)
    # Make copies at the 55-step origin before shifting the origin.
    u = dp.iterate(x, 55-j)[-1]
    if target == base:
        return u
    return u+"0"*(n-2*len(u))+u


def witness_table():
    rows = []
    for n, j, x, seq in examples():
        if n > 99:
            rows.append(f"({x}, {seq[55]}, {seq[62]})")
    return """import DecimalReturn62

/-! Generated by scripts/decimal_four.py from results/decimal_62_widths.txt. -/
namespace DecimalReturn62
set_option maxHeartbeats 0
set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

def witnesses : List Row := [
  %s]

theorem four_at_every_width (n : Nat) (hn : 100 ≤ n) : ∃ x, Four n x := by
  by_cases bound : n < 223
  · have ok : consecutive 100 witnesses = true := by decide +kernel
    exact interval ok n hn (by rw [show witnesses.length = 123 by decide]; omega)
  · have h := large (n-100) (by omega)
    rw [show 100+(n-100) = n by omega] at h
    exact ⟨_,h⟩

theorem visit_52 (n : Nat) (hn : n = 99 ∨ 101 ≤ n) : ∃ x, Example n 52 x := by
  rcases hn with rfl|hn
  · exact ⟨_,shortest_witness⟩
  · obtain ⟨x,h⟩ := four_at_every_width (n-1) (by omega)
    have v := rotate h 3 (by decide)
    rw [ite_eq_left rfl,show n-1+1 = n by omega] at v
    exact ⟨_,v⟩

theorem visit_53_to_55 (n j : Nat) (hn : 100 ≤ n) (lo : 53 ≤ j) (hi : j ≤ 55) :
    ∃ x, Example n j x := by
  obtain ⟨x,h⟩ := four_at_every_width n hn
  have v := rotate h (55-j) (by omega)
  rw [ite_eq_right (by omega),show 55-(55-j) = j by omega] at v
  exact ⟨_,v⟩

#print axioms four_at_every_width
#print axioms visit_52
#print axioms visit_53_to_55
end DecimalReturn62
""" % ",\n  ".join(rows)


def prove(write):
    from scripts import proof_replay
    mods = (*proof_replay.replay.MODULES, "EndAgreement", "DecimalException", "DecimalLengths",
            "DecimalReturn62", "DecimalReturn62Table")
    names = ["DecimalReturn62."+k for k in (
        "four_at_every_width", "visit_52", "visit_53_to_55", "shortest_witness",
        "sample", "large", "rotate", "twin_pair", "run_sound")]
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), mods, names)
    readback = "\n".join(report.pop("statements"))
    check("DecimalReturn62.Four" in readback and "DecimalReturn62.Example" in readback,
          "exported predicates")
    files = [ROOT/"formal"/(m+".lean") for m in mods]+[WIDTHS]
    report["inputs"] = {str(p.relative_to(ROOT)): proof_replay.replay.digest(p) for p in files}
    report["theorems"] = names
    store(PROOF, report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def verify(data, saved, folder, cuda, cache_dir):
    records = coverage(data)
    traces, candidates = trace(records, folder, saved, cache_dir)
    cases, pairs, shortlist, extended, lists = select(candidates, folder, saved, cache_dir)
    short = d.overlaps(cases, pairs, 37)
    if folder:
        sizes, hits = middle(cases, lists, folder, cuda, cache_dir)
    else:
        sizes, hits = saved["trials"], saved["hits"]
    total = counts(cases, pairs, extended, sizes, hits)
    check(total[0]["least_digits"] == witness(99, 52), "small example")
    return dict(data_sha256=sha256(data.encode()).hexdigest(),
                widths_sha256=sha256(WIDTHS.read_bytes()).hexdigest(), records=records,
                traces=traces, candidates=len(candidates), shortlist=shortlist, extended=extended,
                cases=[list(c) for c in cases], short=short, trials=sizes, hits=hits, counts=total)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true", help="repeat CUDA and CPU enumerations")
    ap.add_argument("--native", action="store_true", help="redo the CPU part of the search")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--example", type=int, nargs=2, metavar=("WIDTH", "TIME"))
    ap.add_argument("--cache", type=Path)
    ap.add_argument("--bin-dir", type=Path, default=ROOT/"build/native")
    args = ap.parse_args()
    if args.example:
        if args.write or args.lean or args.native or args.search:
            ap.error("use --example alone")
        try:
            print(witness(*args.example))
        except ValueError as e:
            ap.error(str(e))
        return
    if args.write and not (args.lean or args.search):
        ap.error("--write requires --search or --lean")
    update = args.write and args.search
    if args.search:
        data = "".join(scan_one(p, args.bin_dir, args.cache) for p in range(61, 65))
    else:
        data = DATA.read_text()
    saved = None if update else json.loads(REPORT.read_text())
    folder = args.bin_dir if args.search or args.native else None
    report = verify(data, saved, folder, args.search, args.cache)
    table = witness_table()
    if update:
        DATA.write_text(data)
        LEAN.write_text(table)
    else:
        check(data == DATA.read_text() and LEAN.read_text() == table, "frontier or table")
    store(REPORT, report, update)
    print("Shortest counts", report["counts"][0]["digits"], report["counts"][0]["sums"])
    if args.lean:
        prove(args.write)


if __name__ == "__main__":
    main()
