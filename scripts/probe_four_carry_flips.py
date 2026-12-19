"""Exhaust exactly four internal-carry flips in the base-26 reference layout."""

import argparse
import json
from math import comb, gcd, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from lychrelf.carry_search import prepare_carry_layout, _expressions, _candidate


def probe(layout, base):
    equations = layout["reference"]["equations"]
    dependencies = []
    for row in layout["dependencies"]:
        denominator = lcm(*(x.denominator for x in row.values()))
        integers = {i: int(x * denominator) for i, x in row.items()}
        divisor = gcd(*integers.values())
        dependencies.append({i: x // divisor for i, x in integers.items()})
    rhs = [1 if e.get("overflow_digit") else base * e["carry_out"] - e["carry_in"]
           for e in equations]
    target = tuple(-sum(x * rhs[i] for i, x in row.items()) for row in dependencies)
    columns = [tuple((1 - 2*s["reference_value"])
                     * (base*row.get(s["previous_equation"], 0) - row.get(s["next_equation"], 0))
                     for row in dependencies) for s in layout["slots"]]
    pairs = {}
    for i in range(len(columns)):
        for j in range(i + 1, len(columns)):
            vector = tuple(x + y for x, y in zip(columns[i], columns[j]))
            pairs.setdefault(vector, []).append((i, j))
    expressions, _ = _expressions(layout, base)
    leading = {next(v["index"] for v in layout["reference"]["variables"] if v["phase"] == j)
               for j in range(layout["phase_count"])}
    hits = []
    for vector, left in pairs.items():
        complement = tuple(x - y for x, y in zip(target, vector))
        for a, b in left:
            for c, d in pairs.get(complement, ()):
                # Every four-element set has exactly one increasing split.
                if b >= c:
                    continue
                flips = (a, b, c, d)
                carries = [s["reference_value"] ^ int(i in flips)
                           for i, s in enumerate(layout["slots"])]
                count = len(carries)
                values = [sum(x * (1 if i == count else carries[i]) for i, x in expressions[j].items())
                          for j in range(len(expressions))]
                violations = [{"digit_index": i, "value": str(x),
                               "minimum": int(i in leading), "maximum": base - 1}
                              for i, x in enumerate(values)
                              if x.denominator != 1 or not int(i in leading) <= x < base]
                hit = {"flipped_slot_indices": list(flips), "digit_violations": violations}
                if not violations:
                    phases, certificate = _candidate(layout, base, list(map(int, values)), carries)
                    hit.update(phases=phases, certificate=certificate)
                hits.append(hit)
    return {"base": base, "exact_flip_count": 4,
            "linearly_consistent_assignments": len(hits),
            "legal_digit_assignments": sum(not h["digit_violations"] for h in hits),
            "assignments": hits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("results/base26_four_carry_flips.json"))
    args = parser.parse_args()
    examples = json.loads(Path("results/known_examples.json").read_text())["known_examples"]
    example = next(e for e in examples if e["base"] == 26)
    layout = prepare_carry_layout(26, example["pattern"]["phases"])
    reports = [probe(layout, base) for base in range(2, 37)]
    result = {"experiment": "exactly_four_internal_carry_flips", "reference_base": 26,
              "parameters_used": [0], "internal_carry_count": len(layout["slots"]),
              "flip_sets_per_base": comb(len(layout["slots"]), 4), "reports": reports,
              "scope": "exactly four flips, not all Hamming distances up to four",
              "limitations": ["The fixed final overflow carries are not flipped.",
                              "Only the stated reference layout and parameter origin are covered."]}
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"bases_checked": len(reports), "flip_sets_per_base": result["flip_sets_per_base"],
                      "consistent": [(r["base"], r["linearly_consistent_assignments"])
                                     for r in reports if r["linearly_consistent_assignments"]],
                      "legal_digit_assignments": sum(r["legal_digit_assignments"] for r in reports)}))


if __name__ == "__main__":
    main()
