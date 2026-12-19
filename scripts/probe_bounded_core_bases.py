"""Run one variable-base query with an independent process time cap."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.bounded_core_smt import core_problem, solve

KNOWN_BEFORE_SEARCH = [2,18,26,50,98,146,482,950,1010,1106,1286,1502,1538,1634,34706]


def main():
    if sys.argv[1:] == ["--worker"]:
        print(json.dumps(solve(core_problem(**json.loads(sys.stdin.read())))))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=16)
    parser.add_argument("--minimum-base", type=int, default=2)
    parser.add_argument("--maximum-base", type=int)
    parser.add_argument("--arithmetic", choices=("integer", "bitvector"), default="integer")
    parser.add_argument("--timeout-ms", type=int, default=15000)
    parser.add_argument("--exclude-bases", default=",".join(map(str, KNOWN_BEFORE_SEARCH)))
    parser.add_argument("--output", type=Path, default=ROOT/"results/bounded_core_smt_reproduction.json")
    args = parser.parse_args()
    spec = {"width": args.width, "minimum_base": args.minimum_base, "maximum_base": args.maximum_base,
            "arithmetic": args.arithmetic, "timeout_ms": args.timeout_ms,
            "excluded_bases": [int(x) for x in args.exclude_bases.split(",") if x]}
    problem = core_problem(**spec)
    cap = args.timeout_ms/1000+5
    try:
        completed = subprocess.run([sys.executable, str(Path(__file__).resolve()), "--worker"],
                                   input=json.dumps(spec), text=True, capture_output=True, timeout=cap)
        if completed.returncode:
            row = {"status": "process_failure", "exit_code": completed.returncode,
                   "stdout": completed.stdout, "stderr": completed.stderr}
        else:
            row = json.loads(completed.stdout)
    except subprocess.TimeoutExpired:
        row = {"status": "process_timeout"}
    row.update(specification=spec, process_cap_seconds=cap,
               formula_source=problem["smt2"], formula_sha256=sha256(problem["smt2"].encode()).hexdigest())
    sources = ["lychrelf/bounded_core_smt.py", "lychrelf/core_base_bounds.py",
               "scripts/probe_bounded_core_bases.py"]
    report = {"status": "finite_smt_query_recorded", "rows": [row],
              "sources_sha256": {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in sources},
              "scope": "SAT needs independent integer validation. Unknown and process caps imply no exclusion."}
    args.output.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({"status": row["status"], "base": row.get("base"), "output": str(args.output)}))


if __name__ == "__main__":
    main()
