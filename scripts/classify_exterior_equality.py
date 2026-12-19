"""Save the critical endpoint graph and exact period-twenty overflow grammar."""

from collections import Counter
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.exterior_equality import base_six_upper_bound_words, exterior_critical_components


def main():
    critical = exterior_critical_components(6, -2, 1)
    language = base_six_upper_bound_words(20)
    previous = json.loads((ROOT/"results/exterior_growth_bounds.json").read_text())
    expected = {tuple(word) for word in previous["next_period_twenty"]["endpoint_surviving_representatives"]}
    assert {row["word"] for row in language["representatives"]} == expected
    result = {
        "status": "exact_base_six_upper_growth_endpoint_language_classified",
        "critical_graph": critical, "period_twenty_language": language,
        "period_twenty_primitive_period_counts": dict(Counter(row["primitive_overflow_period"]
                                                               for row in language["representatives"])),
        "anchored_word_counts_by_atom_count": dict(Counter(len(row["atoms"])
                                                           for row in language["anchored_words"])),
        "proof_document": "docs/exterior-equality-language.md",
        "limitations": ["The primitive overflow-word period is not necessarily the full family period.",
                        "Unrestricted rotation classes retain distinct alignments with the four-step bulk orbit.",
                        "Endpoint grammar membership does not decide interior carry closure or nonpalindromicity."]}
    target = ROOT/"results/exterior_equality_language.json"
    target.write_text(json.dumps(result, separators=(",", ":"))+"\n", encoding="utf-8")
    print(json.dumps({"output": str(target), "status": result["status"],
                      "cyclic_component_sizes": [len(component["states"]) for component in critical["cyclic_components"]],
                      "zero_cost_edges": len(critical["zero_reduced_cost_edges"]),
                      "cyclic_edges": critical["cyclic_edge_count"],
                      "anchored_words": language["anchored_word_count"],
                      "all_cyclic_words": language["all_cyclic_word_count"],
                      "bulk_preserving_representatives": language["bulk_preserving_representative_count"]}))


if __name__ == "__main__":
    main()
