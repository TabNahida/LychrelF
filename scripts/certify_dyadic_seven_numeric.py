"""Certify seven-edge column extrema and the complete positive-norm branch."""

from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import certify_dyadic_four_suffixes as old
from certify_suffix_six_support import exact_norm_bounds
from lychrelf.suffix_bitset_support import column_extrema

CHECKPOINT = "results/resolution_checkpoint_verification.json"
CHECKPOINT_SHA = "a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec"
OUTPUT = "results/dyadic_seven_numeric.json.gz"


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    batches = []
    for parity in ("odd", "even"):
        baseline = old.center_numerator(old.word(7, parity, 0), parity)
        increments = []
        for bit in range(len(old.variables(7, parity))):
            changed = old.center_numerator(old.word(7, parity, 1 << bit), parity)
            assert changed[:2] == baseline[:2]
            increments.append([changed[2]-baseline[2], changed[3]-baseline[3]])
        extrema = column_extrema(baseline, increments)
        bounds = exact_norm_bounds(baseline, extrema["rows"])
        assert (len(extrema["rows"]), bounds["maximum_base"]) == (
            (353700, 111488) if parity == "odd" else (165660, 101770))
        batches.append({"parity": parity, "baseline": list(baseline),
                        "increments": increments, "free_bits": len(increments),
                        "all_word_assignments": 1 << len(increments),
                        "exact_column_extrema": extrema,
                        "positive_norm_bounds": bounds})
    maximum = max(row["positive_norm_bounds"]["maximum_base"] for row in batches)
    limits = [[base, old.max_loop_repetitions(base)] for base in range(2, maximum+1, 16)]
    pairs = sorted((n, base) for base, limit in limits for n in range(limit+1))
    frontiers = [old.numeric_frontier(7, n, base) for n, base in pairs]
    assert all(layer["states"] == layer["edges"] for row in frontiers for layer in row["layers"][:-1])
    merges = [{"n": row["n"], "base": row["base"], **layer}
              for row in frontiers for layer in row["layers"] if layer["states"] != layer["edges"]]
    assert [(row["n"], row["base"], row["depth"], row["edges"]-row["states"]) for row in merges] == [
        (0, 2, 7, 3), (1, 2, 7, 3)]
    accepted = [case for row in frontiers for case in row["accepted"]]
    summaries = []
    for case in accepted:
        path = tuple(tuple(map(int, carry)) for carry in case["suffix"])
        form = old.center_numerator(path, case["parity"])
        summaries.append({"n": case["n"], "base": case["base"], "parity": case["parity"],
                          "width": case["integer_witness"]["width"], "value": case["integer_witness"]["value"],
                          "form": list(form), "norm_leading_coefficient": old.norm_polynomial(form)[0]})
    positive = [row for row in summaries if row["norm_leading_coefficient"] > 0]
    assert [(row["n"], row["base"], row["parity"], row["value"]) for row in positive] == [
        (0, 2, "even", "4465"), (0, 2, "even", "12961"), (0, 2, "odd", "26273"),
        (1, 2, "odd", "33521"), (1, 2, "even", "20881"), (1, 2, "odd", "39857")]
    counts = {"reachable_columns": sum(len(row["exact_column_extrema"]["rows"]) for row in batches),
              "positive_norm_columns": sum(len(row["positive_norm_bounds"]["bounded_columns"]) for row in batches),
              "all_word_assignments": sum(row["all_word_assignments"] for row in batches),
              "numeric_pairs": len(pairs), "numeric_layers": sum(len(row["layers"]) for row in frontiers),
              "numeric_states": sum(layer["states"] for row in frontiers for layer in row["layers"]),
              "maximum_encountered_index": max(n for n, _ in pairs),
              "nonterminal_merged_incoming_edges": 0,
              "terminal_merged_incoming_edges": sum(row["edges"]-row["states"] for row in merges),
              "bounded_domain_acceptances": len(accepted), "positive_norm_acceptances": len(positive)}
    assert counts == {"reachable_columns": 519360, "positive_norm_columns": 513014,
                      "all_word_assignments": 2**50+2**46, "numeric_pairs": 9289,
                      "numeric_layers": 65023, "numeric_states": 260176,
                      "maximum_encountered_index": 6, "nonterminal_merged_incoming_edges": 0,
                      "terminal_merged_incoming_edges": 6, "bounded_domain_acceptances": 14,
                      "positive_norm_acceptances": 6}
    first_edges = [[g, f, epsilon, h, 2, 4, -1-epsilon-2*g-4*h, -2-2*epsilon+4*f]
                   for g, f, epsilon, h in product((0, 1), repeat=4)]
    sources = [CHECKPOINT, "docs/dyadic-seven-numeric.md", "scripts/certify_dyadic_seven_numeric.py",
               "scripts/certify_dyadic_four_suffixes.py", "scripts/certify_suffix_six_support.py",
               "lychrelf/suffix_bitset_support.py", "lychrelf/dyadic_chain_acceleration.py",
               "docs/dyadic-chain-acceleration.md", "results/suffix_primitive_conics.json",
               "results/suffix_primitive_conics_validation.json", "docs/suffix-primitive-conics.md",
               "results/dyadic_six_suffixes.json.gz"]
    report = {"status": "positive_norm_seven_edge_numeric_branch_certified",
              "checkpoint": CHECKPOINT, "checkpoint_sha256": CHECKPOINT_SHA,
              "suffix_length": 7, "batches": batches, "numeric_base_maximum": maximum,
              "base_chain_limits": limits, "numeric_frontiers": frontiers,
              "acceptance_summaries": summaries, "terminal_merge_rows": merges,
              "terminal_edges_tested_before_state_deduplication": True,
              "first_edge_translation_row_schema": ["g", "f", "epsilon", "h", "u", "v", "w", "z"],
              "first_edge_translations": first_edges,
              "all_length_first_edge_congruences": ["d+c=0 mod4", "2a-7c=0 mod60", "j=d+(2a+8c)/15=0 mod4"],
              "all_length_reduced_primitive_constant": "Z=25600*(12r^2-27ru+18u^2-A_k); r=j/4, u=(d+e)/15; A_k=8*16^(k-2) odd or 2*16^(k-2) even, k>=2",
              "counts": counts, "positive_norm_branch_complete": True,
              "all_seven_edge_forms_classified": False,
              "scope": "Complete positive-leading norm branch at seven edges for every legal index, and complete bounded digit audit through base111488. Nonpositive forms at unbounded bases remain a separate problem. Terminal merges are retained as separate tested incoming edges.",
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in sources}}
    (ROOT/OUTPUT).write_bytes(gzip.compress((json.dumps(report, separators=(",", ":"))+"\n").encode(), mtime=0))
    print(json.dumps({"status": report["status"], **counts}))


if __name__ == "__main__":
    main()
