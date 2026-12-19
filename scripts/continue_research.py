"""Reproducible follow-up on the saved finite multibase search."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.block_patterns import find_block_cycle
from lychrelf.cli import trajectory
from lychrelf.core import is_palindrome
from lychrelf.proofs import certify_block_seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/multibase_1_1024_steps300.json"))
    parser.add_argument("--output", type=Path, default=Path("results/block_followup.json"))
    parser.add_argument("--steps", type=int, default=600)
    parser.add_argument("--max-period", type=int, default=24)
    parser.add_argument("--max-start", type=int, default=128)
    parser.add_argument("--max-block-width", type=int, default=4)
    parser.add_argument("--all-survivors", action="store_true")
    args = parser.parse_args()
    source = json.loads(args.input.read_text())
    jobs = []
    for block in source["bases"]:
        rows = sorted(block["unresolved"], key=lambda row: row["seed_decimal"])
        chosen = rows if args.all_survivors or block["base"] == 4 else rows[:1]
        jobs.extend((block["base"], row["seed_decimal"]) for row in chosen)
    results = []
    for base, seed in jobs:
        states = trajectory(seed, base, args.steps)
        row = {"base": base, "seed_decimal": seed, "steps_completed": len(states) - 1,
               "last_length": len(states[-1])}
        if is_palindrome(states[-1]):
            row["status"] = "palindrome_found"
        else:
            proposal = find_block_cycle(states, max_period=args.max_period,
                                        max_start=args.max_start,
                                        max_block_width=args.max_block_width)
            row["status"] = "unresolved_within_limit"
            row["pattern"] = proposal
            if proposal is not None:
                row["certificate"] = certify_block_seed(seed, base, proposal)
                if row["certificate"]["status"] == "proved_by_symbolic_block_family":
                    row["status"] = "proved_by_symbolic_block_family"
        results.append(row)
        print(f"base {base}, seed {seed}: {row['status']}", file=sys.stderr, flush=True)
    report = {"source": str(args.input),
              "selection": ("all unresolved saved seeds" if args.all_survivors else
                            "all unresolved base-4 seeds, smallest unresolved seed per other base"),
              "step_limit": args.steps, "max_period": args.max_period,
              "max_start": args.max_start, "max_block_width": args.max_block_width,
              "min_cycles": 6, "results": results,
              "note": "Bounded aligned-chunk discovery; no match is not an impossibility proof."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2) + "\n")


if __name__ == "__main__":
    main()
