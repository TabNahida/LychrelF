"""Enumerate the finite binary core criterion and independently certify hits."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.binary_cores import certify_binary_core, classify_binary_cores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-width", type=int, default=18)
    parser.add_argument("--output", type=Path,
                        default=Path("results/binary_core_catalogue_width18.json"))
    args = parser.parse_args()
    if args.max_width < 2:
        parser.error("maximum core width must be at least two")
    result = classify_binary_cores(args.max_width)
    for row in result["accepted"]:
        row["symbolic_family_certificate"] = certify_binary_core(row["core"])
        if row["symbolic_family_certificate"]["status"] != "verified_symbolic_family":
            raise AssertionError("finite criterion and polynomial certificate disagree")
    result["all_accepted_cores_independently_recertified"] = True
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: result[key] for key in (
        "tested_core_count", "accepted_core_count", "counts_by_width")}))


if __name__ == "__main__":
    main()
