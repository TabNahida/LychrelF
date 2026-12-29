"""Reconstruct two full-depth double returns and check their Lean certificates."""
import argparse
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import decimal_53_long, decimal_53_record, decimal_double  # noqa: E402
from scripts.return_seeds import check, store  # noqa: E402

REFERENCES = {s.WIDTH: s for s in (decimal_53_long, decimal_53_record)}
MIDDLES = {50036: ("5290999928990062430200", "50985066"),
           55143: ("941440999496060541000007", "97899790")}


def reconstruct(depth):
    ref = REFERENCES[depth]
    middle, differences = MIDDLES[depth]
    base = ref.DIGITS.read_text().strip()
    seed = base[:depth]+middle+base[-depth:]
    name = f"decimal_{depth}_twice"
    proof = decimal_double.Double(10, depth, len(seed), ref.BITS*2, differences,
                                  f"DecimalFull{depth}", "twice", "decimal_full_returns",
                                  ROOT/"results"/(name+".txt"),
                                  ROOT/"results"/(name+"_lean.json"), segment=3)
    return proof, seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", choices=tuple(REFERENCES), type=int)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--lean", action="store_true")
    parser.add_argument("--keep", type=Path)
    args = parser.parse_args()
    if args.keep and not args.lean:
        parser.error("--keep requires --lean")
    for depth in ([args.depth] if args.depth else REFERENCES):
        proof, seed = reconstruct(depth)
        program = proof.source(seed)
        if args.write:
            proof.digits.write_text(seed+"\n")
            proof.lean.write_text(program)
        else:
            check(proof.digits.read_text() == seed+"\n", "wrong digits")
            check(proof.lean.read_text() == program, "wrong proof")
        print("Verified", depth, "digits at each end at steps 53 and 106.", flush=True)
        if args.lean:
            with TemporaryDirectory() as folder:
                report = proof.formal((args.keep or Path(folder))/str(depth), seed)
                store(proof.report, report, args.write)
                print("Replayed", report["declarations_checked"], "declarations.", flush=True)


if __name__ == "__main__":
    main()
