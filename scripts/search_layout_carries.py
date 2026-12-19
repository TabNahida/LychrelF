"""Search new carries for a reference layout and certify feasible families."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.carry_search import prepare_carry_layout, solve_carry_layout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/known_examples.json"))
    parser.add_argument("--reference-base", type=int, default=26)
    parser.add_argument("--bases", type=int, nargs="+", default=[26, 10, 14, 20, 24, 2, 3, 4, 8, 11, 17])
    parser.add_argument("--max-nodes", type=int, default=20000)
    parser.add_argument("--output", type=Path, default=Path("results/base26_variable_carries.json"))
    args = parser.parse_args()
    examples = json.loads(args.input.read_text(encoding="utf-8"))["known_examples"]
    example = next(e for e in examples if e["base"] == args.reference_base)
    layout = prepare_carry_layout(example["base"], example["pattern"]["phases"])
    output = {"experiment": "variable_carries_fixed_layout", "source": str(args.input),
              "reference_base": args.reference_base,
              "variables": layout["reference"]["variables"], "carry_slots": layout["slots"],
              "reports": [],
              "limitations": ["Only parameter-zero columns are required during search.",
                              "Positive candidates require the separate universal certificate.",
                              "Search stops at the first finite feasible assignment, even if its universal certificate fails.",
                              "A node limit is never an infeasibility result.",
                              "No other phase lengths, growth layout, or parameter origin are excluded."]}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    for base in args.bases:
        report = solve_carry_layout(layout, base, max_nodes=args.max_nodes)
        output["reports"].append(report)
        args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
        print(json.dumps({k: report[k] for k in ("base", "status", "visited_nodes",
                                                "all_parameter_family_verified")}), flush=True)


if __name__ == "__main__":
    main()
