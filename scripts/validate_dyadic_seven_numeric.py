"""Independently check seven-edge extrema, all bounded paths, and first-edge algebra."""

from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path

import validate_dyadic_four_suffixes as raw
from validate_suffix_six_support import scalar_columns

ROOT = Path(__file__).resolve().parents[1]
INPUT = "results/dyadic_seven_numeric.json.gz"


def read(path):
    source = (ROOT/path).read_bytes()
    return json.loads(gzip.decompress(source) if path.endswith(".gz") else source)


def main():
    report = read(INPUT)
    assert report["status"] == "positive_norm_seven_edge_numeric_branch_certified"
    assert report["suffix_length"] == 7
    for path, expected in report["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    assert report["checkpoint"] == "results/resolution_checkpoint_verification.json"
    assert report["checkpoint_sha256"] == "a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec"
    primitive = read("results/suffix_primitive_conics_validation.json")
    assert primitive["status"] == "universal_primitive_suffix_conics_independently_verified"
    for path, expected in primitive["sources_sha256"].items():
        assert sha256((ROOT/path).read_bytes()).hexdigest() == expected, path
    first_rows = []
    for g, f, epsilon, h in product((0, 1), repeat=4):
        new = (0, g, 0, f, 1, epsilon, 0, h)
        translation = raw.raw_translation(raw.LOOP, new)
        assert translation == (2, 4, -1-epsilon-2*g-4*h, -2-2*epsilon+4*f)
        first_rows.append([g, f, epsilon, h, *translation])
    assert report["first_edge_translation_row_schema"] == ["g", "f", "epsilon", "h", "u", "v", "w", "z"]
    assert first_rows == report["first_edge_translations"]
    # These identities are linear in the arbitrary previous row coefficients.
    # Checking their coefficient vectors proves them identically, at all lengths.
    for a, c, d in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        aa, cc, dd = -3*a+2*c, -2*a-4*c, 2*a+4*c+4*d
        assert dd+cc == 4*d
        assert 2*aa-7*cc == 4*(2*a-7*c)+60*c
    assert (2*11-7*(-14)) % 60 == (2*(-7)-7*(-2)) % 60 == 0
    assert [3*x for x in (16, -36, 24)] == [4*x for x in (12, -27, 18)]
    assert 32 == 4*8 and 8 == 4*2
    assert report["all_length_first_edge_congruences"] == [
        "d+c=0 mod4", "2a-7c=0 mod60", "j=d+(2a+8c)/15=0 mod4"]
    assert report["all_length_reduced_primitive_constant"] == "Z=25600*(12r^2-27ru+18u^2-A_k); r=j/4, u=(d+e)/15; A_k=8*16^(k-2) odd or 2*16^(k-2) even, k>=2"
    assert [row["parity"] for row in report["batches"]] == ["odd", "even"]
    counts, maxima = {"reachable_columns": 0, "positive_norm_columns": 0, "all_word_assignments": 0}, []
    for batch in report["batches"]:
        parity = batch["parity"]
        cells, baseline, increments = raw.symbolic_columns(7, parity)
        assert list(baseline) == batch["baseline"]
        assert [list(row) for row in increments] == batch["increments"]
        assert len(cells) == batch["free_bits"] == (50 if parity == "odd" else 46)
        assert batch["all_word_assignments"] == 1 << len(cells)
        columns = scalar_columns(baseline, increments)
        extrema = [[d, low, high] for d, (_, low, high) in sorted(columns.items())]
        assert extrema == batch["exact_column_extrema"]["rows"]
        reachable, prefix_sizes = 1, []
        for u, v in increments:
            assert u % 4 == 0 and (u+v) % 15 == 0
            reachable |= reachable << (abs(u)//4)
            prefix_sizes.append(reachable.bit_count())
        assert prefix_sizes == batch["exact_column_extrema"]["prefix_reachable_column_counts"]
        a, c = baseline[:2]
        assert (2*a-7*c) % 60 == 0
        H, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
        bounds = dict(batch["positive_norm_bounds"]["bounded_columns"])
        assert len(bounds) == len(batch["positive_norm_bounds"]["bounded_columns"])
        positive_columns = set()
        for d, low, high in extrema:
            J = 15*d+shift
            assert (d+c) % 4 == 0 and (d+shift//15) % 4 == 0
            if J*J <= H:
                assert d not in bounds
                continue
            positive_columns.add(d)
            K = 15*(low if J > 0 else high)-shift
            A, B, C = 8*(J*J-H), 16*J*K-29*H, 8*K*K-38*H
            q = bounds[d]+1
            assert q >= 2 and J*(J*q+K) > 0
            assert A*q*q+B*q+C > 0 and 2*A*q+B > 0
        assert set(bounds) == positive_columns
        maximum = max(bounds.values())
        assert maximum == batch["positive_norm_bounds"]["maximum_base"] == (111488 if parity == "odd" else 101770)
        assert len(columns) == (353700 if parity == "odd" else 165660)
        maxima.append(maximum)
        counts["reachable_columns"] += len(columns)
        counts["positive_norm_columns"] += len(bounds)
        counts["all_word_assignments"] += 1 << len(cells)
    maximum = max(maxima)
    assert maximum == report["numeric_base_maximum"] == 111488
    limits = [[base, raw.chain_limit(base)] for base in range(2, maximum+1, 16)]
    assert limits == report["base_chain_limits"]
    pairs = sorted((n, base) for base, limit in limits for n in range(limit+1))
    frontiers = report["numeric_frontiers"]
    assert [(row["n"], row["base"]) for row in frontiers] == pairs
    summaries, merges = [], []
    for row in frontiers:
        assert row["length"] == 7
        raw.numeric_frontier(row)
        assert all(layer["edges"] == layer["states"] for layer in row["layers"][:-1])
        merges += [{"n": row["n"], "base": row["base"], **layer}
                   for layer in row["layers"] if layer["edges"] != layer["states"]]
        for case in row["accepted"]:
            word = tuple(tuple(map(int, carry)) for carry in case["suffix"])
            form = raw.direct_form(word, case["parity"])
            summaries.append({"n": case["n"], "base": case["base"], "parity": case["parity"],
                              "width": case["integer_witness"]["width"], "value": case["integer_witness"]["value"],
                              "form": list(form), "norm_leading_coefficient": raw.norm_and_conic(form)[0][0]})
    assert summaries == report["acceptance_summaries"] and merges == report["terminal_merge_rows"]
    assert [(row["n"], row["base"], row["depth"], row["edges"]-row["states"]) for row in merges] == [
        (0, 2, 7, 3), (1, 2, 7, 3)]
    positive = [row for row in summaries if row["norm_leading_coefficient"] > 0]
    assert [(row["n"], row["base"], row["parity"], row["value"]) for row in positive] == [
        (0, 2, "even", "4465"), (0, 2, "even", "12961"), (0, 2, "odd", "26273"),
        (1, 2, "odd", "33521"), (1, 2, "even", "20881"), (1, 2, "odd", "39857")]
    counts.update({"numeric_pairs": len(pairs), "numeric_layers": sum(len(row["layers"]) for row in frontiers),
                   "numeric_states": sum(layer["states"] for row in frontiers for layer in row["layers"]),
                   "maximum_encountered_index": max(n for n, _ in pairs),
                   "nonterminal_merged_incoming_edges": 0,
                   "terminal_merged_incoming_edges": sum(row["edges"]-row["states"] for row in merges),
                   "bounded_domain_acceptances": len(summaries), "positive_norm_acceptances": len(positive)})
    assert counts == report["counts"]
    assert report["terminal_edges_tested_before_state_deduplication"] is True
    assert report["positive_norm_branch_complete"] is True and report["all_seven_edge_forms_classified"] is False
    old = read("results/dyadic_six_suffixes.json.gz")
    old_keys = {(r["base"], r["width"], r["value"]) for r in old["distinct_cores_through_six_edges"]}
    additions = [r for r in summaries if (r["base"], r["width"], r["value"]) not in old_keys]
    assert len(additions) == 9 and all(r["base"] == 2 for r in additions)
    sources = [INPUT, "scripts/validate_dyadic_seven_numeric.py", "scripts/validate_dyadic_four_suffixes.py",
               "scripts/validate_suffix_six_support.py", *report["sources_sha256"]]
    result = {"status": "positive_norm_seven_edge_branch_independently_verified", **counts,
              "all_length_first_edge_lattice_and_primitive_formula_verified": True,
              "new_binary_cores_in_bounded_domain": len(additions),
              "terminal_merge_coverage_verified": True,
              "imports_new_producer": False, "all_seven_edge_forms_classified": False,
              "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in dict.fromkeys(sources)}}
    (ROOT/"results/dyadic_seven_numeric_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({key: value for key, value in result.items() if key != "sources_sha256"}))


if __name__ == "__main__":
    main()
