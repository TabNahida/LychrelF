"""Verify saved positive SMT words with integer arithmetic, without a solver."""

from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.bounded_core_smt import core_problem


def validate_metadata(row):
    """Bind normalized search fields to the exact requested formula."""
    inputs = ("width", "minimum_base", "maximum_base", "excluded_bases",
              "fixed_base", "arithmetic", "timeout_ms")
    specification = row.get("specification", {key: row[key] for key in inputs})
    problem = core_problem(**specification)
    for key in inputs+("strict_analytic_base_bound", "bit_width"):
        assert row[key] == problem[key], f"inconsistent search metadata: {key}"
    if "formula_source" in row:
        assert row["formula_source"] == problem["smt2"]
        assert row["formula_sha256"] == sha256(problem["smt2"].encode()).hexdigest()
    return problem


def validate_model(row):
    assert row["status"] == "sat"
    validate_metadata(row)
    b, n = row["base"], row["width"]
    assert type(b) is int and row["minimum_base"] <= b <= row["maximum_base"]
    assert b % 4 == 2 and b not in row["excluded_bases"]
    assert row["fixed_base"] is None or b == row["fixed_base"]
    words = row["words_least_first"]
    assert list(map(len, words)) == [n, n+1, n+1, n+2]

    def value(word):
        assert all(type(d) is int and 0 <= d < b for d in word)
        return sum(d*b**i for i, d in enumerate(word))

    values = [value(word) for word in words]
    targets = values[1:]+[(b-1)*b**(n+1)+b*values[0]]
    for i, word in enumerate(words):
        reverse = value(word[::-1])
        output = values[i]+b*reverse+b-1-b**len(word) if i%2 == 0 else values[i]+reverse+1
        assert output == targets[i]
        assert 0 <= output < b**(len(word)+int(i%2 == 0))
    return {"base": b, "width": n, "half_steps_verified": 4}


def main():
    inputs = ["results/bounded_core_smt_initial_exploration.json",
              "results/bounded_core_smt_followup_exploration.json"]
    formulas, models, counts = [], [], {}
    for name in inputs:
        data = json.loads((ROOT/name).read_text())
        for source, expected in data["sources_sha256"].items():
            assert sha256((ROOT/source).read_bytes()).hexdigest() == expected
        for i, row in enumerate(data["rows"]):
            counts[row["status"]] = counts.get(row["status"], 0)+1
            problem = validate_metadata(row)
            formulas.append({"input": name, "row": i, "formula_source": problem["smt2"],
                             "formula_sha256": sha256(problem["smt2"].encode()).hexdigest()})
            if row["status"] == "sat":
                models.append(validate_model(row))
    assert counts == {"unknown": 7, "sat": 1} and models == [{"base": 2906, "width": 16, "half_steps_verified": 4}]
    formula_path = "results/bounded_core_smt_queries.json.gz"
    (ROOT/formula_path).write_bytes(gzip.compress(json.dumps(formulas, indent=2).encode(), mtime=0))
    sources = inputs+[formula_path, "scripts/validate_bounded_core_smt.py",
                      "scripts/probe_bounded_core_bases.py", "lychrelf/bounded_core_smt.py",
                      "lychrelf/core_base_bounds.py", "docs/base2906-smt-family.md"]
    result = {"status": "saved_positive_smt_models_verified_without_solver", "query_status_counts": counts,
              "models": models, "reconstructed_queries": len(formulas),
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "Positive integer witnesses only. The seven unknown queries imply no exclusion or complete classification."}
    (ROOT/"results/bounded_core_smt_validation.json").write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({k: result[k] for k in ("status", "query_status_counts", "models", "reconstructed_queries")}))


if __name__ == "__main__":
    main()
