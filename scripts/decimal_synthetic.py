"""Verify the two real records and the Laurent and comparison theorems."""

from __future__ import annotations

import argparse
from math import gcd
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_signal as signal  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

LEAN = ROOT / "results/decimal_synthetic_lean.json"
MODULES = signal.MODULES[:signal.MODULES.index("SignalLabel")+1] + (
    "SyntheticRows", "SyntheticSplit", "SyntheticPulse", "SyntheticLaurent", "SyntheticDomain",
    "SyntheticQuotient", "SyntheticFinite", "SyntheticAction", "SyntheticRecord",
    "SyntheticClosure", "SyntheticBounds", "DecimalSynthetic",
)
KEYS = tuple("DecimalSynthetic."+name for name in (
    "bridge", "limit", "quantitative", "compare_cuts", "lengths", "diagonal_rank", "narrow",
    "Term.record_iso", "Term.jump_iso", "Term.iso", "Term.realized_zero", "Term.fraction",
    "Term.distinguish", "Term.both_signs", "Term.number_exact", "Term.small_word",
    "Term.multiply_word", "Term.proper", "Term.jump_index", "Term.double", "Term.periodic",
    "Term.antiperiodic", "Term.bracket", "Term.Index.unique", "Term.normal", "Term.integral",
    "Term.difference_kernel", "Term.faithful", "Term.localization", "Term.exact", "Term.clear",
    "observed", "generates", "kernel", "pulse_primitive", "pulse_value", "pulse_unit",
    "classifier", "decomposition", "no_overlap", "split", "annihilate", "determinant", "solve",
    "Lin.ends",
)) + ("DecimalSignal.observed", "DecimalSignal.pair_diff", "DecimalSignal.intact",
      "DecimalSignal.compressed", "DecimalSignal.constant_term", "DecimalSignal.linear_term")


def replay(write, folder):
    from scripts import proof_replay as pr
    data = pr.verify(folder, MODULES, list(KEYS))
    data["inputs"] = {"formal/"+m+".lean": pr.replay.digest(ROOT/"formal"/(m+".lean"))
                      for m in MODULES}
    store(LEAN, data, write)
    print("Replayed", data["declarations_checked"], "declarations.", flush=True)


def residues(blocks, n):
    """Ordinary and antiperiodic closures of the same finite word."""
    a, b = signal.A, signal.B
    check(n > 0 and len(blocks) == n, "empty or truncated record")
    moduli = (a**n-b**n, a**n+b**n)
    out = []
    for m in moduli:
        z = a*pow(b, -1, m) % m
        r = 0
        for label in blocks:
            r = (z*r+label) % m
        out.append(r)
    return tuple(out)


def labels(row):
    """Recover the normalized labels directly from the two decimal observations."""
    bits = row["history"]
    check(len(bits) == 106 and set(bits) <= {"0", "1"}, "neutral alphabet")
    out = []
    for t in (0, 53):
        value, rest = divmod(signal.score(tuple(map(int, bits[t:t+53]))), 5*signal.C)
        check(rest == 0 and 0 <= 2*value < signal.N, "label bound")
        out.append(value)
    return out


def verify():
    a, b = signal.A, signal.B
    left, right = map(labels, signal.observed())
    check(left[0]-right[0] == right[1]-left[1] == -2*b//5, "observed jump")
    x, y = residues(left, 2), residues(right, 2)
    n, k = a*a-b*b, a*a+b*b
    check((x[0]-y[0]) % n and (x[1]-y[1]) % k, "two residue tests")
    check(gcd(x[0]-y[0], n) == a-b and gcd(x[1]-y[1], k) == 1, "jump index")
    return x, y


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", action="store_true", help="replay both proof checkers")
    ap.add_argument("--write", action="store_true", help="refresh the verified report")
    args = ap.parse_args()
    verify()
    print("Both signs distinguish the two observed records.", flush=True)
    if args.lean or args.write:
        with TemporaryDirectory() as folder:
            replay(args.write, Path(folder))


if __name__ == "__main__":
    main()
