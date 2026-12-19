"""Package a constant-center chain and its seed-residue-compatible family."""

from hashlib import sha256
import gzip
import json
import multiprocessing
from pathlib import Path
import queue
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_completion import solve_problem
from lychrelf.raw_plateau_history import candidate_ancestor_digit, compressed_step, seed_residue
from lychrelf.uniform_plateau_buffers import alignment_classes, center_records, inflate_records, uniform_center_problem

DISCOVERY = "results/uniform_plateau_buffers_discovery.json"
FORMULA = "results/uniform_plateau_buffers_P11.smt2"
REPORT = "results/uniform_plateau_buffers.json"
SAVED_ORBIT = "results/reachable_plateau_carries.json.gz"


def solver_worker(channel, problem):
    try:
        channel.put(solve_problem(problem))
    except Exception as error:
        channel.put({"status": "error", "message": str(error)})


def rediscover():
    problem = uniform_center_problem()
    channel = multiprocessing.Queue()
    process = multiprocessing.Process(target=solver_worker, args=(channel, problem))
    process.start()
    try:
        result = channel.get(timeout=18)
    except queue.Empty:
        result = {"status": "process_timeout", "process_cap_seconds": 18}
    finally:
        if process.is_alive():
            process.terminate()
        process.join()
    print(json.dumps(result))


def main():
    if sys.argv[1:] == ["--rediscover"]:
        rediscover()
        return
    if sys.argv[1:]:
        raise SystemExit("no arguments or --rediscover expected")
    discovery = json.loads((ROOT/DISCOVERY).read_text())
    assert discovery["status"] == "sat"
    problem = uniform_center_problem()
    assert problem["smt2"] == (ROOT/FORMULA).read_text()
    assert sha256(problem["smt2"].encode()).hexdigest() == discovery["formula_sha256"]
    records = center_records(discovery["chain_least_first"], 1634, 3, 37)
    final = discovery["chain_least_first"][-1]
    residue = sum(final[1:]) % 1633
    alignments = alignment_classes(1634, len(final), residue, records[-1]["center_digit"], 385)
    first = alignments[0]
    assert first == {"remainder": 34, "quotient": 4, "extra_digits": 1574, "matched_residue": 402}
    expanded = inflate_records(records, first["extra_digits"])
    for before, after in zip(expanded, expanded[1:]):
        assert compressed_step(before[1:], 1634) == after[1:]
    assert candidate_ancestor_digit(expanded[-1], 1634) == 0
    orbit = json.loads(gzip.decompress((ROOT/SAVED_ORBIT).read_bytes()))
    orbit = next(row for row in orbit["rows"] if row["summary"]["base"] == 1634)
    comparison = orbit["records"][len(expanded[-1])-3]
    assert comparison["step"] == 1626 and (comparison["a"], comparison["e"]) == (953, 0)
    witness = {"base": 1634, "raw_predecessor_depth": 11, "input_width": 1618,
               "output_width": 1629, "decision_depth": 3, "drive_requested": 1,
               "fixed_final_digits": [], "chain_least_first": expanded}
    sources = ["lychrelf/uniform_plateau_buffers.py", "scripts/probe_uniform_plateau_buffers.py",
               "lychrelf/raw_plateau_history.py", "lychrelf/raw_plateau_completion.py",
               "docs/uniform-plateau-buffers.md", DISCOVERY, FORMULA, SAVED_ORBIT]
    result = {"status": "infinite_P11_depth_three_family_matches_seed_reversal_residues",
              "base": 1634, "digit_order": "least_significant_first_fixed_width",
              "source_and_artifact_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
              "discovery_query": {"solver_limit_ms": 15000, "process_cap_seconds": 18,
                                  "queries_executed": 1, "result": "sat"},
              "protected_center_records": records,
              "small_witness": discovery,
              "residue_alignment": {"modulus": 1633, "seed_residue_period": 385,
                  "unexpanded_width": 55, "unexpanded_residue": residue, "final_center_digit": 390,
                  "classes": alignments, "minimum_insertion": first,
                  "full_matching_period": 628705,
                  "scope": "Complete arithmetic classification within this one constant-center insertion family."},
              "first_residue_matched_witness": witness,
              "infinite_family": {"index_range": "j >= 0", "extra_digits": "1574 + 628705*j",
                  "initial_center_length": "1611 + 628705*j", "final_center_length": "1578 + 628705*j",
                  "raw_output_width": "1629 + 628705*j", "predecessor_depth": 11,
                  "decision_depth": 3, "drive": 1, "matching_moduli": [1633, 1635],
                  "seed_reachability_claimed": False},
              "saved_seed_comparison": comparison,
              "base1634_existing_021_map_cap": 8190, "base1634_021_maps_added": 0,
              "scope": "An all-width fixed-history obstruction proved by center inflation; the maximal-history seed selector remains valid."}
    (ROOT/REPORT).write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "first_width": 1629,
                      "insertion": 1574, "family_width_increment": 628705}))


if __name__ == "__main__":
    main()
