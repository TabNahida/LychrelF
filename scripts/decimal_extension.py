"""Validate a full 53-row gate board, the activation times and the proof exports."""

from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_signal as signal, decimal_synthetic as synthetic  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_extension_lean.json"
REPORT = ROOT / "results/decimal_extension.json"
MODULES = (signal.MODULES + synthetic.MODULES[synthetic.MODULES.index("SyntheticRows"):] + (
    "ResetDigit", "ResetSecond", "ResetEvent", "StripPadded",
    "MarkCell", "MarkLayers", "MarkFeedback", "MarkTail",
    "ExtensionRow", "ExtensionCone", "ExtensionStrip", "ExtensionBlock", "ExtensionBoard",
    "ExtensionExact", "ExtensionFront", "ExtensionPivot", "ExtensionRank", "ExtensionEncoding",
    "DecimalExtension",
))
KEYS = tuple("DecimalExtension."+name for name in (
    "family", "durable", "projected", "marked_of_plain", "transfer", "interior", "missing",
    "one_input", "reduce_test", "test_iff", "phase_zero", "finite_pattern", "finite_marked",
    "Board.make", "Board.read", "assemble", "match_edge", "stitch_cell", "walk", "on_block",
    "whole", "uniform_width", "uniformly", "compact", "finite_exact", "extend", "From.unique",
    "From.marked", "Cone.data", "Cone.identify", "Cone.detect", "Cone.width", "Row.bits",
    "Row.mode", "Row.restore", "Row.output", "Row.output_gain", "profile", "pivot", "fresh_gain",
    "Pattern.width", "event_bound", "event_later", "event_count", "separated", "lag",
    "no_uniform_lag", "independent", "at_pivot", "decode", "separate", "signs", "realized",
    "price",
)) + ("DecimalSignal.projection_test", "DecimalPanel.real_mark", "DecimalMark.safe",
      "DecimalMark.tail", "DecimalSynthetic.Term.both_signs", "DecimalSynthetic.limit")


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def pairs(x, cap):
    check(x.isdecimal() and not x.startswith("0") and len(x) <= cap, "bad decimal input")
    return bytes(ord(a)+ord(b)-96 for a, b in zip(x, x[::-1])) + bytes(cap-len(x))


def gates(x, y):
    """Reconstruct cut offsets from actual addition. Beyond the last gate
    all offsets and low carries vanish. The signed high offset is stored +1.
    """
    d = 10**(len(y)-len(x))
    a = c = 0
    result = bytearray([2])
    for left, right, high in zip(x, reversed(x), y):
        q = ord(left)+ord(right)-96
        a, c = q+10*a-d*(ord(high)-48), (q+c)//10
        check(-1 <= a < d, "invalid high offset")
        result.append(2*(a+1)+c)
    return bytes(result)


def rowbits(x, n):
    cap = len(x)+53*n
    rows = []
    for i in range(53*n):
        y = signal.advance(x)
        check(10**(len(y)-len(x)) == signal.D[i % 53], "wrong growth bit")
        check(y != y[::-1], "unmarked output")
        rows.append(gates(x, y).ljust(cap+1, b"\x02"))
        x = y
    return rows, x


def offsets(code):
    return code//2-1, code & 1


def audit(x, n, rows, marked=True):
    """Only x, n and a finite rectangle of cut labels are inputs.
    No future integers, final sums or temporal wrap are supplied.
    """
    cap = len(x)+53*n
    check(n > 0 and len(rows) == 53*n, "board shape")
    w = len(x)
    pivots = []
    for i, row in enumerate(rows):
        d = signal.D[i % 53]
        check(len(row) == cap+1 and row[0] == 2 and max(row) < 2*d+2, "gate range")
        check(d == 1 or row[1] < 2 or row[1] & 1, "invalid leading digit")
        if marked:
            allowed = (2, 5) if d == 10 else (2,)
            check(any(z not in allowed for z in row[:w+1]), "missing inside witness")
        if d == 10:
            check(row[w] & 1 and all(not (past[w] & 1) for past in rows[:i]), "pivot")
            pivots.append(i)
            w += 1
    check(w == len(x)+21*n, "gain count")
    q = pairs(x, cap)
    for r in range(n):
        bundle = rows[53*r:53*r+53]
        result = bytearray()
        for j in range(cap):
            tape = [(d, offsets(row[j]), offsets(row[j+1]))
                    for d, row in zip(signal.D, bundle, strict=True)]
            hits = signal.project(tape)
            check(hits == signal.possible(tape), "column projection disagrees")
            check(len(hits) == 1 and hits[0][0] == q[j], "entrance or handoff")
            result.append(hits[0][1])
        q = bytes(result)
    return q, pivots


def residue_signatures(w, n, rows):
    """Evaluate the 21n basis vectors, their sum over F2 and the zero vector."""
    data = [0]*len(rows)
    columns = []
    for j in range(w, w+21*n):
        c = [row[j] & 1 for row in rows]
        data = [a ^ b for a, b in zip(data, c, strict=True)]
        columns.append(c)
    columns += [data, [0]*len(rows)]
    all_residues = [set(), set()]
    for column in columns:
        labels = []
        for i in range(0, len(column), 53):
            a, b = divmod(signal.score(column[i:i+53]), 5*signal.C)
            check(not b, "label integrality")
            labels.append(a)
        for seen, value in zip(all_residues, synthetic.residues(labels, n), strict=True):
            check(value not in seen, "residue collision")
            seen.add(value)
    return len(columns)


def verify():
    digits = (ROOT/"results/decimal_55143.txt").read_text().strip()
    x = digits[:180]+digits[-180:]
    for _ in range(47):
        x = signal.advance(x)
    n = 19
    rows, y = rowbits(x, n)
    q, pivots = audit(x, n, rows)
    check(q == pairs(y, len(x)+53*n), "exit check")
    offsets_tested = residue_signatures(len(x), n, rows)
    t = 53*n
    while t < 20*53:
        z = signal.advance(y)
        if len(z)-len(y) != int(signal.W[t % 53]):
            break
        check(z != z[::-1], "unexpected palindrome")
        t += 1
        y = z
    check(t == 1033, "first failure")
    return {
        "source": "decimal_55143.txt", "keep_each_end": 180, "advance": 47, "start": x,
        "phase": signal.W, "complete_blocks": n, "rows": 53*n, "columns": len(x)+53*n,
        "column_tests": n*(len(x)+53*n), "pivots": len(pivots), "gain_times": pivots[:21],
        "binary_signatures_checked_per_sign": offsets_tested,
        "first_growth_mismatch_addition": t+1,
        "low_trace_sha256": sha256(b"".join(bytes(v & 1 for v in row) for row in rows)).hexdigest(),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true")
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    data = verify()
    store(REPORT, data, args.write)
    print(data["column_tests"], "block columns verified.", flush=True)
    if args.lean:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
