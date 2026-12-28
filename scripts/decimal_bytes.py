"""Check every four-column decimal input used by both CUDA word formulas."""
from __future__ import annotations

import argparse
from itertools import product
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.return_seeds import check, store  # noqa: E402

WORD = 0xffffffff
NINES = 0x09090909
REPORT = ROOT/"results/decimal_bytes_lean.json"


def biased(w, e):
    z = (w+0xf6f6f6f6+e) & WORD
    return ((z & 0x0f0f0f0f)+((z >> 7) & 0x01010101)*10) & 0x0f0f0f0f


def literal(w, e):
    z = w+0x76767676+e
    h = 0
    for _ in range(4):
        h = (z+((2*h) & WORD)) & 0x80808080
    return (w+((2*h) & WORD)+e-10*(h >> 7)) & WORD


def exhaustive():
    count = 0
    for digits in product(range(19), repeat=4):
        w = int.from_bytes(bytes(digits), "little")
        for e in (0, 1):
            c = e
            out = bytearray()
            for q in digits:
                c, d = divmod(q+c, 10)
                out.append(d)
            expected = int.from_bytes(out, "little")
            check(biased(w, e) == literal(w, e) == expected, "wrong output digits")
            check(c == (w+e > NINES), "wrong outgoing carry")
            check(w == NINES or c == (w > NINES), "unexpected propagation")
            count += 1
    return count


def proof(write=False):
    from scripts import proof_replay as pr
    names = ("decimal", "direct", "carry", "propagate")
    with TemporaryDirectory() as tmp:
        report = pr.verify(Path(tmp), ("DecimalBytes",), ["DecimalBytes."+k for k in names])
    path = "formal/DecimalBytes.lean"
    report["inputs"] = {path: pr.replay.digest(ROOT/path)}
    store(REPORT, report, write)
    print("Replayed", report["declarations_checked"], "declarations")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write and not args.lean:
        parser.error("--write requires --lean")
    print("Verified", exhaustive(), "words with incoming carry")
    if args.lean:
        proof(args.write)


if __name__ == "__main__":
    main()
