"""Package exact insertion arithmetic and a bounded nonseed buffer chain."""

from hashlib import sha256
import gzip
import json
from math import gcd
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_history import compressed_step, seed_residue
from lychrelf.uniform_plateau_buffers import bulk_digit
from lychrelf.uniform_buffer_arithmetic import character_eligibility, insertion_classes, period_one_problem, return_period_divisor


def word_digest(word):
    return sha256(json.dumps(word, separators=(",", ":")).encode()).hexdigest()


def main():
    if sys.argv[1:]:
        raise SystemExit("this certificate writer takes no arguments")
    exploration_path = "results/uniform_buffer_arithmetic_exploration.json"
    exploration = json.loads((ROOT/exploration_path).read_text())
    for query in exploration["period_one_queries"]:
        parameters = query["buffer_period_constraint"]
        problem = period_one_problem(parameters["outer"], parameters["center_digit"])
        assert sha256(problem["smt2"].encode()).hexdigest() == query["formula_sha256"]
    classifications = []
    for center in (22, 23, 71, 0):
        common = gcd(center, 1633)
        residues = [r for r in range(1633) if character_eligibility(r, center)]
        sample = insertion_classes(1634, 55, residues[0], center, 385)
        classifications.append({"center_representative": center, "center_gcd": common,
            "number_of_center_digits": sum(gcd(x, 1633) == common for x in range(1634)),
            "matchable_residue_count": len(residues), "classes_per_matchable_residue": len(sample["classes"]),
            "complete_insertion_period": sample["insertion_period"],
            "return_period_divisor_without_seed_matching": return_period_divisor(center, matches_seed_residue=False),
            "return_period_divisor_with_seed_matching": return_period_divisor(center, matches_seed_residue=True)})
    small = []
    for base, period in ((4, 3), (6, 2), (10, 9), (14, 6)):
        for width in range(2, 6):
            for center in range(base):
                for residue in range(base - 1):
                    row = insertion_classes(base, width, residue, center, period)
                    small.append({"base": base, "width": width, "center": center, "residue": residue,
                                  "seed_period": period, "insertion_period": row["insertion_period"],
                                  "extra_classes": [item["extra_digits"] for item in row["classes"]]})
    frozen_path = "results/uniform_plateau_buffers.json"
    original = json.loads((ROOT/frozen_path).read_text())
    word = original["first_residue_matched_witness"]["chain_least_first"][0]
    orbit_path = "results/reachable_plateau_carries.json.gz"
    orbit = next(row for row in json.loads(gzip.decompress((ROOT/orbit_path).read_bytes()))["rows"]
                 if row["summary"]["base"] == 1634)["records"]
    left, right, center = [0, 0, 852], [1633, 476, 892], 22
    phases, checkpoints, allowed = [], {}, None
    for phase in range(129):
        compressed = word[1:]
        flank, length = 3 + 2 * phase, 1611 - 3 * phase
        assert compressed == left + [center] * length + right
        assert len(left) == len(right) == flank
        assert sum(compressed) % 1633 == seed_residue(1634, len(word))
        classes = insertion_classes(1634, len(word), sum(compressed) % 1633, center, 385)
        insertions = [r["extra_digits"] for r in classes["classes"]]
        if allowed is None:
            allowed = insertions
        assert insertions == allowed
        saved = orbit[len(word) - 3]
        low, high = compressed[:4], compressed[-4:][::-1]
        assert (low, high) != (saved["low"], saved["high"])
        radial = [compressed[i] + compressed[-1-i] for i in range((len(compressed)+1)//2)]
        stable = (compressed[0], compressed[-1]) == (1630, 1)
        depth = next((i for i in range(1, len(radial)) if radial[i] != 1633), None) if stable else None
        reduced = flank
        while reduced and left[reduced-1] == center and right[flank-reduced] == center:
            reduced -= 1
        phases.append({"phase": phase, "raw_width": len(word), "protected_center_length": length,
                       "center_digit": center, "conservative_flank_width": flank,
                       "minimum_equal_flank_width_with_this_bulk_digit": reduced,
                       "compressed_residue": sum(compressed) % 1633,
                       "stable_endpoints": stable, "stable_decision_depth": depth,
                       "radial_prefix": radial[:4], "low_four": low, "high_four": high,
                       "saved_seed_step": saved["step"], "saved_seed_low_four": saved["low"],
                       "saved_seed_high_four": saved["high"], "word_sha256": word_digest(word)})
        if phase in (0, 11, 64, 128):
            checkpoints[str(phase)] = word
        if phase == 128:
            break
        # Four center copies suffice to determine the next exact flanks.
        representative = compressed_step(left + [center] * 4 + right, 1634)
        assert representative is not None
        center = bulk_digit(1634, center)
        next_flank = flank + 2
        assert representative[next_flank:-next_flank] == [center]
        left, right = representative[:next_flank], representative[-next_flank:]
        following = compressed_step(compressed, 1634)
        assert following is not None
        word = [1] + following
    sources = ["lychrelf/uniform_buffer_arithmetic.py", "scripts/probe_uniform_buffer_arithmetic.py",
               "lychrelf/uniform_plateau_buffers.py", "lychrelf/raw_plateau_history.py",
               "lychrelf/raw_plateau_completion.py", "docs/uniform-buffer-arithmetic.md",
               exploration_path, frozen_path, orbit_path]
    report = {"status": "exact_buffer_residue_classes_return_period_obstructions_and_finite_history_controls",
              "source_and_artifact_sha256": {p: sha256((ROOT/p).read_bytes()).hexdigest() for p in sources},
              "base1634_classification": classifications, "small_base_insertion_controls": small,
              "nonunit_obstruction_example": {"base": 1634, "compressed_flanks": [[1542], [0]],
                  "center_digit": 23, "minimum_center_length": 4, "fixed_residue_mod_23": 1,
                  "three_r_plus_two_mod_23": 5, "seed_match_possible": False},
              "forward_control": {"map_cap": 128, "maps_completed": 128, "status": "continuing_at_cap",
                  "initial_raw_width": 1618, "final_raw_width": 1746, "phases": phases,
                  "checkpoints_least_first": checkpoints, "common_successful_extra_classes": allowed,
                  "known_history_at_final_state": 128,
                  "final_stable_depth_three_counterexample_claimed": False,
                  "actual_seed_maps_added": 0, "existing_actual_seed_cap": 8190},
              "arbitrary_history_construction_claimed": False,
              "infinite_buffer_trajectory_claimed": False,
              "negative_solver_observations_used_as_theorems": False}
    (ROOT/"results/uniform_buffer_arithmetic.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": report["status"], "classification": classifications,
                      "small_arithmetic_cases": len(small), "nonseed_maps_verified": 128}))


if __name__ == "__main__":
    main()
