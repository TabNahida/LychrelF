"""Classify the binary inputs 1..65535 up to four explicit propositions."""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import pairwise
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import half_cycles, proof_replay  # noqa: E402
from scripts.half_cycles import add  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

PIVOTS = (4262, 17498, 33378, 33898)
MODULES = (*half_cycles.MODULES, "PowerAncestors", "PowerCount", "EvenEntrance",
           "PositiveSteps", "FrontierBits", "FrontierScan", "FrontierLogic",
           "FrontierCount", "FrontierTotals")
KEYS = ["Frontier."+k for k in ("flipOK", "classify", "census4261", "census8191",
        "census16383", "census17497", "census32767", "census65535", "tells", "tally")]
CODES = ROOT/"results/binary_frontier.txt"
REPORT = ROOT/"results/binary_frontier.json"
LEAN = ROOT/"results/binary_frontier_lean.json"


def shift(x, steps):
    for _ in range(steps):
        x = add(x)
    return x


def build():
    """A positive-time outcome is shared by all inputs with the same first image."""
    targets = {shift(n, 9): i+2 for i, n in enumerate(PIVOTS)}
    check(len(targets) == 4, "duplicate targets")
    cache = {}
    words = bytearray()
    for n in range(1, 65536):
        x = add(n)
        flag = 0 if x == 2*n else 8
        path = []
        while x not in cache:
            y = add(x)
            if x*2 == y:
                cache[x] = 0
            elif x in targets:
                cache[x] = targets[x]
            elif x >= 8 and shift(y, 3) == 2*x+3*(1 << (x.bit_length()-1)):
                cache[x] = 1
            else:
                path.append(x)
                check(len(path) < 4096, "no certificate")
                x = y
        outcome = cache[x]
        for a in reversed(path):
            outcome += 16
            cache[a] = outcome
        words.extend((outcome+flag).to_bytes(2, "little"))
    return bytes(words)


def text(words):
    values = (int.from_bytes(words[i:i+2], "little") for i in range(0, len(words), 2))
    stream = "".join(f"{v:04x}" for v in values)
    return "".join(stream[i:i+128]+"\n" for i in range(0, len(stream), 128))


def decode(s):
    data = bytes.fromhex(s)
    check(len(data) == 2*65535, "wrong table size")
    words = bytearray(data)
    words[::2], words[1::2] = data[1::2], data[::2]
    check(text(words) == s, "noncanonical hex")
    return bytes(words)


EDGES = (1, 4262, 8192, 16384, 17498, 24576, 32768, 40960, 49152, 57344, 65536)


def pages(start, end, words):
    out = ["import FrontierScan", "", "namespace Frontier", "set_option maxRecDepth 40000",
           "set_option maxHeartbeats 180000000"]
    proofs, rows = [], []
    for i in range(start, end, 256):
        size = min(256, end-i)
        word = int.from_bytes(words[2*(i-1):2*(i+size-1)], "little")
        out.append(f"def pg{i} : Page := ⟨{size},0x{word:x}⟩")
        out.append(f"theorem check{i} : scan {size} {i} pg{i}.data=true := by decide +kernel")
        proofs.append(f"check{i}")
        rows.append(f"pg{i}")
    out.append(f"def block{start} : List Page := ["+",".join(rows)+"]")
    out.append(f"theorem ok{start} : good {start} block{start} := ⟨"+",".join(proofs)+",trivial⟩")
    out.append(f"theorem len{start} : len block{start}={end-start} := by decide +kernel")
    out.append("end Frontier")
    return "\n".join(out)+"\n"


def tallies(words, start, end):
    codes = [words[2*(i-1)] % 16 for i in range(start, end)]
    return [sum((v >= 8 or not strict) and min(v % 8, 5) == j for v in codes)
            for strict in (False, True) for j in range(1, 6)]


def totals(start, end, words):
    counts = " ".join(map(str, tallies(words, start, end)))
    return (f"import Frontier{start}\nimport FrontierTotals\n\nnamespace Frontier\n"
            "set_option maxRecDepth 32000\nset_option maxHeartbeats 180000000\n"
            f"theorem tbl{start} : Table block{start} {counts} := by decide +kernel\n"
            "end Frontier\n")


def collected(words, edges=EDGES):
    out = [f"import Counts{i}" for i in edges[:-1]]
    out += ["", "namespace Frontier", "open Half", "set_option maxRecDepth 36000",
            "set_option maxHeartbeats 70000000", ""]
    for i, j in pairwise(edges):
        t = j-1
        val = tallies(words, 1, j)
        counts = " ".join(map(str, val))
        if i == 1:
            out += [f"def all{t} := block1", f"theorem data{t} : good 1 all{t} := ok1",
                    f"theorem size{t} : len all{t}={t} := len1",
                    f"theorem table{t} : Table all{t} {counts} := tbl1"]
        else:
            out += [f"def all{t} := all{i-1} ++ block{i}",
                    f"theorem data{t} : good 1 all{t} := by",
                    f"  apply concat data{i-1};rw [size{i-1}];exact ok{i}",
                    f"theorem size{t} : len all{t}={t} := by",
                    f"  rw [all{t},lenAdd,size{i-1},len{i}]",
                    f"theorem table{t} : Table all{t} {counts} := table{i-1}.plus tbl{i}"]
        first = " ".join(map(str, val[:5]))
        second = " ".join(map(str, val[5:]))
        out += [f"theorem census{t} : count false 1 {t}=term {first} ∧",
                f"    count true 1 {t}=term {second} :=",
                f"  table{t}.counts data{t} size{t}", ""]
    t = edges[-1]-1
    out += [f"def code (n : Nat) := entry all{t} (n-1)",
            f"theorem classify {{n : Nat}} (p : 0<n) (h : n≤{t}) :",
            "    (Positive n ↔ Answer (code n%8)) ∧",
            "    (Strict n ↔ Answer (code n%8) ∧ code n/8%2=1) := by",
            f"  have d := atIndex data{t} (i:=n-1) (by rw [size{t}];omega)",
            "  rw [show 1+(n-1)=n by omega] at d",
            "  exact tells p d", "", "#print axioms classify", f"#print axioms census{t}",
            "end Frontier"]
    return "\n".join(out)+"\n"


def sources(words):
    for i, j in pairwise(EDGES):
        yield f"Frontier{i}", pages(i, j, words)
        yield f"Counts{i}", totals(i, j, words)
    yield "FrontierAll", collected(words)


def formal(folder, words):
    kernels = proof_replay.replay.Kernels(folder)
    for name in MODULES:
        shutil.copyfile(ROOT/"formal"/(name+".lean"), folder/(name+".lean"))
        kernels.compile(name)
    for name, src in sources(words):
        (folder/(name+".lean")).write_text(src)
        print("Checking", name, flush=True)
        kernels.compile(name)
    return proof_replay.verify_export(kernels, "FrontierAll", KEYS)


def report(words):
    check(len(words) == 131070, "missing inputs")
    hits = [[] for _ in range(6)]
    for i in range(0, len(words), 2):
        word = int.from_bytes(words[i:i+2], "little")
        check(word % 8 < 6, "unexpected code")
        hits[word % 8].append((word//16+1, i//2+1, bool(word & 8)))
    outcomes = []
    for i, group in enumerate(hits):
        delay = max(t for t, _, _ in group)
        record = [n for t, n, _ in group if t == delay]
        outcomes.append(dict(code=i, size=len(group), least=group[0][1],
                             greatest_delay=delay, least_at_delay=record[0],
                             count_at_delay=len(record),
                             palindromic_inputs=sum(not f for _, _, f in group)))
    conditional = []
    for end in EDGES[1:]:
        numbers = tallies(words, 1, end)
        conditional.append(dict(through=end-1, positive=numbers[:5], strict=numbers[5:]))
    exceptions = [n for group in hits[2:] for _, n, flag in group if not flag]
    refs = [dict(seed=n, step=9, target=shift(n, 9)) for n in PIVOTS]
    return dict(sha256=sha256(text(words).encode()).hexdigest(), references=refs,
                outcomes=outcomes, counts=conditional, palindromic_referrals=exceptions)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--search", action="store_true")
    ap.add_argument("--native", type=Path, default=ROOT/"build/native")
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    if args.write and not (args.search or args.lean):
        ap.error("--write requires --search or --lean")
    src = (subprocess.check_output([args.native/"binary_frontier"], text=True)
           if args.search else CODES.read_text())
    words = decode(src)
    check(words == build(), "Python and table disagree")
    write = args.write and args.search
    if write:
        CODES.write_text(src)
    check(src == CODES.read_text(), "table changed")
    result = report(words)
    store(REPORT, result, write)
    print(result["counts"][-1], flush=True)
    if args.lean:
        with TemporaryDirectory() as tmp:
            store(LEAN, formal(Path(tmp), words), args.write)


if __name__ == "__main__":
    main()
