"""Certificates for longer blank buffers between two copies of 196.

The native solver proposes a proof. Python checks every local obligation
by place values, with no trust in its search order or memoization.
"""
from __future__ import annotations

import argparse
from collections import Counter
import lzma
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_padded as p  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

native = p.pairs.ENGINE/"decimal_padded_lower"
archive = ROOT/"results/decimal_padded_lower.txt.xz"
report = ROOT/"results/decimal_padded_lower.json"

# k: (number of excluded steps, maximum extra pairs).
# None means neither extension nor one-step carry restrictions are allowed.
CUTS = {17: (84, 4), 18: (84, None), 20: (104, 0), 21: (104, None),
        24: (139, 2), 25: (151, None), 28: (165, None), 32: (200, None)}
FORMAL = (17, 20, 24, 25, 28, 32)
# A free path at the largest k in an interval projects to every smaller k.
MARKS = {17: 70, 20: 85, 24: 105, 27: 152, 31: 166}
PATH17 = "0000000000100111010000001010110100000100000000000000010111000001000000"
EXAMPLES = {17: "045019998996", 18: "0880002494999", 19: "7102800001140799999",
            20: "4305000052909979999", 21: "0605202004009999096",
            22: "30000900601940299", 23: "1051390070039919999949"}


def height(k):
    j = max(n for n in FORMAL if n <= k)
    return j, CUTS[j][0]+1


def generate():
    for k, (t, budget) in CUTS.items():
        args = [native, str(k), str(t)]
        if budget is not None:
            args.append(str(budget))
        raw = subprocess.check_output(args)
        check(raw and not raw.startswith(b"?") and raw.endswith(b"\n"), "no lower proof")
        yield f"! {k} {raw.count(bytes([10]))}\n".encode()+raw
    for k, t in MARKS.items():
        row = subprocess.check_output([native, str(k), str(t)])
        check(row.startswith(b"? ") and row.count(b"\n") == 1, "missing mark")
        yield f"? {k} ".encode()+row[2:]


def read(lines, k):
    nodes = [(b"", 0, ())]
    t, budget = CUTS[k]
    for line in lines:
        p.pairs.read_node(line, nodes, t)
        q, _, ids = nodes[-1]
        check(len(q) <= k+3+(budget or 0), "excess depth")
        if budget is None:
            check(len(ids) == 2, "not a free proof")
    q, n, ids = nodes[-1]
    check((q, n) == (p.pattern(k), t) and len(ids) != 1, "wrong or conditional root")
    return nodes


def trace(k, bits):
    check(len(bits) == MARKS[k] and set(bits) <= {"0", "1"}, "bad path")
    q, lock = p.pattern(k), 2
    conflicts = []
    for i, c in enumerate(bits):
        if lock not in (2, int(c)):
            conflicts.append(i+1)
        same, q, lock = p.d.edges(q)[int(c)]
        check(same == (i == len(bits)-1), "not a first mark")
    if k == 17:
        check(not conflicts and bits == PATH17, "unexpected path for 17 zeros")
    return conflicts


def records(src, select=None):
    stream = iter(src)
    for k in CUTS:
        tag, index, n = next(stream).decode("ascii").split()
        check(tag == "!" and int(index) == k and int(n)>0, "bad header")
        if select not in (None, k):
            for _ in range(int(n)):
                next(stream)
            continue
        raw = b"".join(next(stream) for _ in range(int(n)))
        yield k, raw, read(raw.decode("ascii").splitlines(), k)
    for k in MARKS:
        tag, index, bits = next(stream).decode("ascii").split()
        check((tag, int(index)) == ("?", k), "wrong path order")
        yield k, bits, None
    check(next(stream, None) is None, "trailing data")


def witness(k, middle, t):
    x = p.start(k, middle)
    first, result = p.expiry(x, t)
    check(first == t, "wrong hitting time")
    return dict(zeros=k, first=t, middle=middle, start=x, palindrome=result)


def summary():
    levels, paths = [], []
    with lzma.open(archive, "rb") as src:
        for k, raw, nodes in records(src):
            if nodes is None:
                paths.append(dict(zeros=k, predicted=MARKS[k], path=raw,
                                  forced_carry_conflicts=trace(k, raw)))
                continue
            counts = Counter(len(c) for _, _, c in nodes)
            levels.append(dict(zeros=k, through=CUTS[k][0], free=CUTS[k][1] is None,
                               nodes=len(nodes)-1, locks=counts[1], splits=counts[19],
                               sha256=p.pairs.digest(raw)))
    # The left end of the first free interval and the last earlier hit.
    base, roots = p.lower()
    check(roots[13][0] == 70 and p.unrestricted(base, p.pattern(13), 70), "bad first interval")
    prior = witness(16, p.EXAMPLES[16], 70)
    endpoints = [witness(k, z, height(k)[1]) for k, z in EXAMPLES.items()]
    return dict(archive=p.d.db.digest(archive), levels=levels, marks=paths,
                previous=prior, examples=endpoints)


def programs(k, nodes, size=2000):
    parent = p.MODULES[-1]
    for a in range(1, len(nodes), size):
        b = min(a+size, len(nodes))
        name = f"Blank{k}_{a//size}"
        body = [f"import {parent}", f"namespace DecimalDelay.Padded196.K{k}",
                "set_option maxRecDepth 8192", "set_option maxHeartbeats 18000000", ""]
        body.extend(p.pairs.lean_node(nodes, j) for j in range(a, b))
        if b == len(nodes):
            t = CUTS[k][0]
            body.extend(["", f"theorem lower : Safe (pattern {k}) false {t} := b{b-1}",
                         f"theorem original : guard 196 {t} := transfer lower"])
            if k == 17:
                path = "["+",".join(PATH17)+"]"
                body.append(f"theorem false70 : route (pattern 17) {path} = true := by decide +kernel")
            for j, middle in EXAMPLES.items():
                if height(j)[0] == k:
                    word = "["+",".join(middle)+"]"
                    body.append(f"theorem exact{j} : Exact {j} {t+1} {word} :=\n"
                                "  certify (fuel := 200) (inherited lower (by decide)) "
                                "(by decide +kernel)")
            prior = p.EXAMPLES[16] if k == 17 else EXAMPLES.get(k-1)
            if prior is not None:
                lo = 70 if k == 17 else height(k-1)[1]
                word = "["+",".join(prior)+"]"
                body.append(f"theorem sharpCut : Threshold {k} {lo} {t} :=\n"
                            f"  numeric (k := {k-1}) (z := {word}) (fuel := 200) "
                            "lower (by decide +kernel)")
        body.extend(["", f"end DecimalDelay.Padded196.K{k}", ""])
        yield name, "\n".join(body)
        parent = name


def proof_path(k):
    return ROOT/f"results/decimal_padded_k{k}_lean.json"


def proof(folder, k, write):
    from scripts import proof_replay as pr
    with lzma.open(archive, "rb") as src:
        _, raw, nodes = next(records(src, k))
    kernel = pr.replay.Kernels(folder)
    srcs, files = {}, {}
    for module in p.MODULES:
        path = ROOT/"formal"/(module+".lean")
        shutil.copyfile(path, folder/path.name)
        kernel.compile(module)
        srcs["formal/"+path.name] = pr.replay.digest(path)
    for name, text in programs(k, nodes):
        path = folder/(name+".lean")
        path.write_text(text)
        files[path.name] = pr.replay.digest(path)
        print("Compiling", name, flush=True)
        kernel.compile(name)
    names = ["lower", "original"]+[f"exact{j}" for j in EXAMPLES if height(j)[0] == k]
    if k == 17:
        names.append("false70")
    if k == 17 or k-1 in EXAMPLES:
        names.append("sharpCut")
    result = pr.verify_export(kernel, name, [f"DecimalDelay.Padded196.K{k}."+s for s in names])
    result.update(inputs=srcs, programs=files, certificate_sha256=p.pairs.digest(raw))
    store(proof_path(k), result, write)
    print("Replayed", result["declarations_checked"], "declarations.", flush=True)


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    mode = arg.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true", help="also regenerate all C++ proofs")
    mode.add_argument("--lean", type=int, choices=FORMAL, help="two-kernel replay at this k")
    arg.add_argument("--write", action="store_true")
    opts = arg.parse_args()
    if opts.lean:
        with TemporaryDirectory() as tmp:
            proof(Path(tmp), opts.lean, opts.write)
        return
    if opts.verify:
        data = b"".join(generate())
        if opts.write:
            # Validate the proposed records before writing the compressed file.
            for k, row, nodes in records(data.splitlines(keepends=True)):
                if nodes is None:
                    trace(k, row)
            archive.write_bytes(lzma.compress(data))
        else:
            check(lzma.decompress(archive.read_bytes()) == data, "native output differs")
    data = summary()
    store(report, data, opts.write)
    for row in data["levels"]:
        print(row["zeros"], row["through"], row["nodes"])


if __name__ == "__main__":
    main()
