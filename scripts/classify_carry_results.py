"""Compare certified carry-search solutions with saved reference families."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.families import equivalence_witness


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path("results/base26_variable_carries.json"))
    parser.add_argument("--output", type=Path, default=Path("results/base26_variable_carry_alignment.json"))
    args = parser.parse_args()
    source = json.loads(args.input.read_text())
    catalogue = json.loads(Path("results/family_catalogue_1_1024.json").read_text())
    controls = json.loads(Path("results/known_examples.json").read_text())
    references = [(g["group_id"], g["base"], g["representative_phases"])
                  for g in catalogue["groups"]]
    references += [(f"reference_base_{e['base']}", e["base"], e["pattern"]["phases"])
                   for e in controls["known_examples"]]
    reports = []
    for candidate in source["reports"]:
        if not candidate.get("all_parameter_family_verified"):
            continue
        matches = []
        for name, base, phases in references:
            if base != candidate["base"]:
                continue
            witness = equivalence_witness(base, phases, candidate["phases"])
            if witness is not None:
                matches.append({"reference": name, "witness": witness})
        reports.append({"base": candidate["base"], "matches": matches})
    result = {"experiment": "carry_solution_exact_tail_alignment", "source": str(args.input),
              "reports": reports,
              "note": "Every comparison independently recertifies both families; "
                      "an absent match would not prove distinct numerical orbits."}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(reports))


if __name__ == "__main__":
    main()
