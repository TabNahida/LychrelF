"""Build and replay Lean certificates for sets of decimal middle sums."""
from pathlib import Path
from tempfile import TemporaryDirectory

from scripts import decimal_lifetime as dl, proof_replay
from scripts.return_seeds import check, store

MODULES = ("CodedLychrel", "EndpointGrowth", "DyadicGrowth", "Ordinary",
           "RunCertificate", "EndAgreement", "EndPattern", "DecimalLifetime",
           "DecimalTracking", "DecimalBatch")


def total(s):
    return int(s or "0") + int(s[::-1] or "0")


def header(frames):
    return ["import DecimalBatch", "import " + frames, "",
            "-- Generated from the verified middle-sum tables.",
            "namespace DecimalBatch", "open Coded EndPattern DecimalLifetime DecimalTracking",
            "set_option maxHeartbeats 80000000", "set_option maxRecDepth 32768", ""]


def columns(seeds, d, h, length):
    """Take d observed pairs, with h of them in the repeating row."""
    s = seeds[0]
    m = len(s) - 2*d
    a, b = s[h:d], s[-d:-h]
    inputs = set()
    rows = [set() for _ in range(length)]
    for x in seeds:
        check(len(x) == len(s) and x[:d] == s[:d] and x[-d:] == s[-d:], "shared ends")
        inputs.add(total(x[d:-d]))
        for layer in rows:
            x = str(int(x) + int(x[::-1]))
            check(len(x)-2*h <= 128, "fixed-width reverse range")
            layer.add(total(x[h:-h]))
    return m, a, b, sorted(inputs), [sorted(r) for r in rows]


def group(lines, keys, name, row, edge, batch, n, r, d, regular=False):
    """Check all distinct starting totals at once.

    Regular rows start after three copies of a nine-pair block.
    Neutral rows use a one-pair block and no additional fixed digits.
    """
    m, a, b, sums, rest = batch
    numbers = dl.numeral_list
    offset = "3+k" if regular else "k"
    first = "34+9*(3+k)" if regular else str(d)+"+1*k"
    depth = str(d) + ("+9*k" if regular else "+k")
    middle = f"({numbers(a)} ++ x ++ {numbers(b)})" if regular else "x"
    lines.extend([f"def sums{name} : List Nat :=", "  " + numbers(sums),
                  f"def next{name} : List (List Nat) :=",
                  "  [" + ",\n   ".join(numbers(v) for v in rest) + "]", "",
                  f"theorem {name} (k : Nat) {{x : Word 10}} (w : x.length = {m})",
                  f"    (h : total x ∈ sums{name}) :",
                  f"    Returns {row} ({offset}) {middle} ({depth}) {m} {n} {r} := by",
                  f"  have result := batch (n:={n}) (r:={r}) (m:={m})",
                  f"    (a:={numbers(a)}) (b:={numbers(b)}) sums{name} next{name}",
                  f"    {edge} (by decide +kernel) (by decide +kernel) ({offset}) w h",
                  f"  change Returns {row} ({offset}) _ ({first}+{len(a)}) {m} {n} {r} at result",
                  f"  rw [show {first}+{len(a)} = {depth} by omega] at result"])
    if regular:
        lines.append("  exact result")
    else:
        lines.append("  simpa only [List.nil_append,List.append_nil] using result")
    lines.extend(["", "#print axioms " + name, ""])
    keys.append("DecimalBatch." + name)


def replay(stem, frames, files, keys, write):
    modules = (*MODULES, frames, *files)
    for name, text in files.items():
        f = dl.ROOT/"formal"/(name+".lean")
        if write:
            f.write_text(text)
        check(f.read_text() == text, "generated source "+name)
    with TemporaryDirectory() as tmp:
        report = proof_replay.verify(Path(tmp), modules, keys+["DecimalBatch.trace", "DecimalBatch.batch"])
    paths = [Path("formal")/(m+".lean") for m in modules]
    report["inputs"] = {str(p): proof_replay.replay.digest(dl.ROOT/p) for p in paths}
    store(dl.ROOT/"results"/(stem+"_lean.json"), report, write)
    print("Replayed", report["declarations_checked"], "declarations")
