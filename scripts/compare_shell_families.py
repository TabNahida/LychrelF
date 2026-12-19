"""Recheck saved shell successes and align their tails with known families."""

import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.families import equivalence_witness
from lychrelf.powers import power_of_two_phases
from lychrelf.proofs import certify_seed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, nargs="*", default=[
        Path("results/symbolic_shell_search.json"),
        Path("results/symbolic_shell_search_wide.json")])
    parser.add_argument("--catalogue", type=Path,
                        default=Path("results/family_catalogue_1_1024.json"))
    parser.add_argument("--output", type=Path,
                        default=Path("results/symbolic_shell_equivalences.json"))
    args = parser.parse_args()
    groups = json.loads(args.catalogue.read_text(encoding="utf-8"))["groups"]
    rows = []
    for path in args.inputs:
        report = json.loads(path.read_text(encoding="utf-8"))
        for record in report["certificates"]:
            base = record["base"]
            proposal = record["orbit_certificate"]["proposal"]
            seed = record["parameter_zero_seed_certificate"]["seed_decimal"]
            checked = certify_seed(seed, base, proposal)
            row = {"source": str(path), "base": base, "core": record["core"],
                   "seed_decimal": seed, "recertified_seed_status": checked["status"],
                   "alignments": []}
            if checked["status"] == "proved_by_symbolic_family":
                references = [
                    (f"catalogue seed {g['representative_seed_decimal']}", g["representative_phases"])
                    for g in groups if g["base"] == base]
                if base >= 2 and not base & (base - 1):
                    references.append(("uniform power-of-two construction", power_of_two_phases(base)))
                for label, phases in references:
                    witness = equivalence_witness(base, phases, proposal["phases"])
                    if witness is not None:
                        row["alignments"].append({"reference": label, "witness": witness})
            rows.append(row)
    output = {"experiment": "saved_symbolic_shell_tail_alignment",
              "catalogue": str(args.catalogue), "templates": rows,
              "total_templates": len(rows),
              "recertified_templates": sum(r["recertified_seed_status"] == "proved_by_symbolic_family" for r in rows),
              "aligned_templates": sum(bool(r["alignments"]) for r in rows),
              "note": "Alignment proves equality of eventual affine tails under "
                      "rotation and integer parameter shift. A missing alignment "
                      "would not prove disjointness or novelty."}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(output, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({key: output[key] for key in (
        "total_templates", "recertified_templates", "aligned_templates")}))


if __name__ == "__main__":
    main()
