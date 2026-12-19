"""Find opposite-drive P_11 completions with the same four outer pairs.

Z3 is optional and used only by this discovery script. Each query runs in a
fresh worker with a solver timeout and an independent wall-clock process cap.
"""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from lychrelf.raw_plateau_completion import completion_problem, solve_problem


SOURCES = ("lychrelf/raw_plateau_completion.py", "scripts/probe_raw_plateau_completion.py")


def bounded_query(parameters, *, process_cap_seconds=22):
    started = time.monotonic()
    try:
        completed = subprocess.run(
            [sys.executable, str(Path(__file__).resolve()), "--worker"],
            input=json.dumps(parameters), text=True, capture_output=True,
            timeout=process_cap_seconds, check=True)
    except subprocess.TimeoutExpired:
        return {"status": "process_timeout", "parameters": parameters,
                "process_cap_seconds": process_cap_seconds,
                "elapsed_seconds": time.monotonic() - started}
    result = json.loads(completed.stdout)
    result["process_cap_seconds"] = process_cap_seconds
    return result


def main():
    if sys.argv[1:] == ["--worker"]:
        parameters = json.load(sys.stdin)
        problem = completion_problem(**parameters)
        result = solve_problem(problem)
        result["formula_sha256"] = sha256(problem["smt2"].encode()).hexdigest()
        print(json.dumps(result))
        return
    if sys.argv[1:]:
        raise SystemExit("no arguments or --worker expected")
    parameters = {"base": 1634, "predecessor_depth": 11, "input_width": 8,
                  "decision_depth": 3, "drive": 1, "timeout_ms": 15000,
                  "fixed_digits": [(0, 1), (1, 1630), (2, 3), (3, 1630),
                                   (-1, 1), (-2, 1630), (-3, 3), (-4, 1631)]}
    first = bounded_query(parameters)
    if first["status"] != "sat":
        print(json.dumps(first))
        raise SystemExit("bounded discovery did not find its first witness")
    word = first["chain_least_first"][-1]
    fixed = [(i, word[i]) for i in range(4)] + [(-1-i, word[-1-i]) for i in range(4)]
    second_parameters = dict(parameters, drive=0, fixed_digits=fixed)
    second = bounded_query(second_parameters)
    if second["status"] != "sat":
        print(json.dumps(second))
        raise SystemExit("bounded discovery did not find the opposite-drive completion")
    formulas = []
    for label, current in (("drive1", parameters), ("drive0", second_parameters)):
        relative = f"results/raw_plateau_completion_{label}.smt2"
        (ROOT / relative).write_text(completion_problem(**current)["smt2"])
        formulas.append(relative)
    result = {
        "status": "opposite_drive_exact_eleven_predecessor_witnesses_found",
        "scope": "Two finite exact P_11 chains; no Q021 seed reachability or infinite plateau claim.",
        "digit_order": "least_significant_first_with_fixed_width_leading_zeros",
        "matching_outer_folded_pairs": 4,
        "base1634_orbit_maps_added": 0,
        "base1634_existing_orbit_map_cap": 8190,
        "sources_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in SOURCES},
        "formulas_sha256": {path: sha256((ROOT/path).read_bytes()).hexdigest() for path in formulas},
        "witnesses": [first, second],
    }
    (ROOT/"results/raw_plateau_completion.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"],
                      "output_widths": [w["output_width"] for w in result["witnesses"]],
                      "solver_seconds": [w["elapsed_seconds"] for w in result["witnesses"]]}))


if __name__ == "__main__":
    main()
