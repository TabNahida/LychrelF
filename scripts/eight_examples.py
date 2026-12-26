"""Two synchronized but disjoint eight-step orbits in odd bases.

The search is optional. The verifier needs only the four digit lines.
"""
from __future__ import annotations

import argparse
from io import BytesIO
from pathlib import Path
import json
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import paired_seeds as pairs, proof_replay, switch_codes as switches  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

DIGITS = ROOT / "results/eight_examples.txt"
REPORT = ROOT / "results/eight_examples.json"
LEAN = ROOT / "results/eight_examples_lean.json"
NAME = "EightExamples"
SOURCE = ROOT / "formal" / (NAME + ".lean")
MODULES = (*pairs.replay.MODULES, NAME)
# Search phase zero is a short center. Rotate and remove one padding pair
# before the first growth to get an earlier representative on each orbit.
SEARCH = tuple((b, "00010001", c, 0, w, r)
               for b, w, r in ((1045, 1292, 32), (2889, 245, 185))
               for c in ("00101101", "11010010"))
OFFSETS = (3, 3, 7, 7)


def rotate(s, i):
    return s[i:] + s[:i]


def earlier(job, i):
    b, bits, c, _, w, radius = job
    return (b, rotate(bits, i), rotate(c, i), bits[:i].count("1"), w, radius-1)


JOBS = tuple(earlier(job, i) for job, i in zip(SEARCH, OFFSETS, strict=True))


def shorten(job, seed, i):
    _, _, _, _, w, _ = job
    word, a = pairs.phases(job, seed)[i]
    check((word[w], word[-w-1]) == (a, job[0]-1-a), "missing padding")
    return word[:w] + word[w+1:-w-1] + word[-w:]


def generate(binary):
    seeds = pairs.generate(binary, SEARCH)
    return [shorten(job, seed, i) for job, seed, i in zip(SEARCH, seeds, OFFSETS, strict=True)]


def read():
    return [tuple(map(int, line.split(","))) for line in DIGITS.read_text().splitlines()]


def source(seeds):
    terms = []
    for i, (job, seed) in enumerate(zip(JOBS, seeds, strict=True)):
        term = pairs.theorem(job, seed)
        if i % 2:
            for key in ("start", "rest", "base"):
                term = term.replace(key + str(job[0]), key + "Twin" + str(job[0]))
        terms.append(term)
    return pairs.ct.PREAMBLE + "".join(terms) + "\nend Catalogue\n"


def twins(i, seeds):
    a, d = JOBS[i:i+2]
    b, bits, c, e, w, r = a
    check(d == (b, bits, complement_bits(c), e, w, r), "complementary carries")
    x, y = seeds[i:i+2]
    check(all(u+v == b-1 for u, v in zip(x[w:-w], y[w:-w], strict=True)), "centers")
    u, v = pairs.phases(a, x), pairs.phases(d, y)
    depths = []
    for (first, p), (second, q) in zip(u, v, strict=True):
        check(len(first) == len(second) and p+q == b-1, "alignment")
        pos = next((j+1 for j in range(w) if first[j] != second[j]
                    or first[-1-j] != second[-1-j]), None)
        check(pos is not None, "indistinguishable ends")
        depths.append(pos)
    # Back at the original phase the switch theorem applies, including
    # at the step at which the center goes from long to short.
    rows = []
    for j, phases in enumerate((u, v), i):
        seed = phases[8-OFFSETS[j]][0]
        row = switches.record(f"eight:{j+1}", SEARCH[j], seed)
        check(shorten(SEARCH[j], seed, OFFSETS[j]) == seeds[j], "recovery")
        rows.append(row)
    return dict(base=b, separating_pairs=depths, switches=rows)


def complement_bits(bits):
    return "".join(str(1-int(t)) for t in bits)


def verify(seeds, *, write=False):
    buf = BytesIO()
    report = pairs.survey(JOBS, seeds, buf)
    report["twins"] = [twins(i, seeds) for i in range(0, len(seeds), 2)]
    lean = source(seeds)
    if write:
        DIGITS.write_bytes(buf.getvalue())
        SOURCE.write_text(lean)
    else:
        check(buf.getvalue() == DIGITS.read_bytes(), "digit lines")
        check(lean == SOURCE.read_text(), "Lean source")
    store(REPORT, report, write)
    return report


def bind_exports(proof, goals):
    """Nanoda's printer hides the base implicit in Coded.Lychrel.

    Check both arguments in the kernel-checked application trees.
    """
    names, nodes = {0: ""}, {}
    found = set()

    def unpack(i):
        args = []
        while isinstance(nodes[i], tuple):
            i, arg = nodes[i]
            args.append(arg)
        return nodes[i], args[::-1]

    def number(i):
        head, args = unpack(i)
        if args:
            check(head == "OfNat.ofNat" and len(args) == 3 and nodes[args[0]] == "Nat",
                  "natural number")
            check(unpack(args[2]) == ("instOfNatNat", [args[1]]), "numeric instance")
            head = nodes[args[1]]
        return pairs.replay.integer(head)

    with proof.open("rb") as stream:
        for raw in stream:
            item = json.loads(raw)
            if "in" in item:
                tag = item.get("str") or item["num"]
                names[item["in"]] = (names[tag["pre"]] + "." +
                                     str(tag.get("str", tag.get("i")))).lstrip(".")
            if "natVal" in item:
                nodes[item["ie"]] = item["natVal"]
            if "const" in item:
                nodes[item["ie"]] = names[item["const"]["name"]]
            if "app" in item:
                nodes[item["ie"]] = item["app"]["fn"], item["app"]["arg"]
            if "thm" in item:
                t = item["thm"]
                key = names[t["name"]]
                if key in goals:
                    row = goals[key]
                    head, args = unpack(t["type"])
                    check(key not in found and head == "Coded.Lychrel" and len(args) == 3,
                          "export statement")
                    b = number(args[0])
                    check(b == row["base"], "export base")
                    check(pairs.replay.fingerprint(b, number(args[2]), row["length"]) ==
                          row["seed_sha256"], "exported seed")
                    found.add(key)
    check(found == set(goals), "incomplete export")


def formal(folder, report):
    keys = [f"Catalogue.base{'Twin' if i % 2 else ''}{job[0]}" for i, job in enumerate(JOBS)]
    proof = proof_replay.verify(folder, MODULES, keys)
    proof.pop("statements")
    bind_exports(folder / (NAME + ".ndjson"), dict(zip(keys, report["entries"], strict=True)))
    return dict(inputs={"formal/" + m + ".lean": pairs.replay.digest(ROOT / "formal" / (m + ".lean"))
                        for m in MODULES},
                digit_index_sha256=pairs.replay.digest(REPORT), theorems=keys, proof=proof)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--bin-dir", type=Path, default=ROOT / "build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--keep", type=Path, help="keep Lean modules and exports in this folder")
    ap.add_argument("--write", action="store_true", help="replace the requested results")
    args = ap.parse_args()
    if args.keep and not args.lean:
        ap.error("--keep needs --lean")
    if args.write and not (args.search or args.lean):
        ap.error("--write needs --search or --lean")
    seeds = generate(args.bin_dir / "paired_short") if args.search else read()
    report = verify(seeds, write=args.search and args.write)
    print("Verified", report["bases"], "bases and", report["digits"], "digits", flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, formal(args.keep or Path(tmp), report), args.write)


if __name__ == "__main__":
    main()
