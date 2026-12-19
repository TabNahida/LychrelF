"""Record exact base-rigidity witnesses for the published control families."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.carry_skeletons import analyze_carry_skeleton


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/known_examples.json"))
    parser.add_argument("--output", type=Path, default=Path("results/known_carry_skeletons.json"))
    args = parser.parse_args()
    reports = []
    for example in json.loads(args.input.read_text(encoding="utf-8"))["known_examples"]:
        report = analyze_carry_skeleton(example["base"], example["pattern"]["phases"])
        reports.append(report)
        print(json.dumps({key: report[key] for key in (
            "reference_base", "digit_unknown_count", "equation_count", "rank",
            "free_dimension", "status", "required_base")}), flush=True)
    output = {"experiment": "exact_necessary_column_systems", "source": str(args.input),
              "reports": reports,
              "note": "The finite equations are necessary for an all-parameter "
                      "transfer. Their exact linear combinations force each reference "
                      "base. This does not exclude a different carry pattern or layout."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
