"""Probe one explicit digit template across bases, then certify matches.

Template: 1,0,(b-1)^k,(b-2),(b-1),0^(k+offset), with default k=2, offset=1.
The proof for every power-of-two base is in docs/power-of-two-family.md;
the bounded comparison with other bases is only discovery evidence.
"""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.cli import trajectory
from lychrelf.core import format_digits, int_from_digits, is_palindrome
from lychrelf.patterns import find_affine_cycle
from lychrelf.proofs import certify_seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bases", type=int, nargs="+", default=list(range(2, 37)) + [64, 128, 256])
    parser.add_argument("--steps", type=int, default=200)
    parser.add_argument("--k", type=int, default=2)
    parser.add_argument("--suffix-offsets", type=int, nargs="+", default=[1])
    parser.add_argument("--max-period", type=int, default=24)
    parser.add_argument("--output", type=Path, default=Path("results/structured_base_probe.json"))
    args = parser.parse_args()
    if args.k < 2 or any(args.k + offset < 0 for offset in args.suffix_offsets):
        parser.error("need k >= 2 and nonnegative suffix lengths")
    rows = []
    for base, offset in ((b, offset) for b in args.bases for offset in args.suffix_offsets):
        word = (1, 0) + (base-1,) * args.k + (base-2, base-1) + (0,) * (args.k + offset)
        seed = int_from_digits(word[::-1], base)
        states = trajectory(seed, base, args.steps)
        row = {"base": base, "k": args.k, "suffix_offset": offset, "seed_decimal": seed,
               "seed_digits": format_digits(word[::-1], base),
               "steps_completed": len(states)-1,
               "status": "palindrome_found" if is_palindrome(states[-1]) else "unresolved_within_limit"}
        proposal = find_affine_cycle(states, max_period=args.max_period)
        if proposal is not None:
            row["pattern"] = proposal
            row["certificate"] = certify_seed(seed, base, proposal)
            if row["certificate"]["status"] == "proved_by_symbolic_family":
                row["status"] = "proved_by_symbolic_family"
        rows.append(row)
    result = {"template_most_first": "1,0,(b-1)^k,(b-2),(b-1),0^(k+suffix_offset)",
              "k": args.k, "suffix_offsets": args.suffix_offsets,
              "step_limit": args.steps, "max_period": args.max_period,
              "max_start": 64, "min_cycles": 6, "results": rows,
              "note": "Fixed-base certificates are exact. The universal base theorem requires the separate algebraic proof."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    main()
