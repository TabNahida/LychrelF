#!/usr/bin/env python3
"""Bind the earlier research inventory, ordinary results, proof replays and focused tests."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.check_scalar_pulse_checkpoint import check_text, digest, inventory  # noqa: E402
from scripts.validate_binary_guarded_returns import preserve  # noqa: E402
from scripts import verify_one_run_frontiers as frontier  # noqa: E402

BASELINE = "results/odd_kernel_ancestry_head_stability_verification.json"
REFERENCE = "c5e30ee1ddedf2d000336578acd0cd8e9209eb8c29e27a062c09d8ef87ea262f"
MANIFEST = "results/one_run_checkpoint_verification.json"
LOG = "results/one_run_checkpoint_tests.log"
SUMMARY = "results/one_run_checkpoint_test_summary.json"
OVERVIEWS = {"README.md", "docs/experiments.md"}
MODULES = ["tests.test_"+tag for tag in (
    "core", "blocks", "block_patterns", "certificates", "examples", "powers", "known_mutations",
    "one_run_boundaries", "one_run_modular", "one_run_periods", "one_run_reverse_periods",
    "exterior_automaton", "exterior_block_lift", "exterior_equality", "exterior_growth_lift",
    "exterior_universal_bounds", "one_run_censuses", "odd_one_run", "short_periods",
    "one_run_density", "coded_orbits", "paired_periods", "temporal_center", "alternating_groups", "growth",
    "atg", "native_scan", "local_replay", "formal_suite", "power_ancestors", "entrance_tensor",
    "short_ancestors", "six_cuts", "positive_steps", "five_chains")]


def check(ok, why):
    if not ok:
        raise ValueError(why)


def read(path):
    return json.loads((ROOT/path).read_bytes())


def prior():
    check(digest(BASELINE) == REFERENCE, "previous manifest")
    data = read(BASELINE)
    old = set(data["inherited_non_overview_files_sha256"]) | set(data["new_files_sha256"])
    check(len(old) == 2523 and old.isdisjoint(OVERVIEWS | {BASELINE}), "previous inventory")
    return old | {BASELINE} | OVERVIEWS


def hashes(names):
    return {f: digest(f) for f in sorted(names)}


def new_sources():
    fresh = inventory()-prior()
    return hashes(f for f in fresh if f.endswith((".py", ".cpp", ".hpp", ".lean"))
                  or f == "CMakeLists.txt")


def test_summary(text, inputs):
    match = re.search(r"\nRan (\d+) tests in ([0-9.]+)s\n", text)
    check(match and text.rstrip().endswith("OK"), text[-2500:])
    check(len(re.findall(r"^test_\S+ .* \.\.\. ok$", text, re.M)) == int(match[1]),
          "missing test log entries")
    return dict(status="passed", tests=int(match[1]), unittest_seconds=float(match[2]),
                modules=MODULES, baseline=BASELINE, baseline_sha256=REFERENCE,
                inherited_full_suite_rerun=False, test_log=LOG, test_log_sha256=digest(LOG),
                new_sources_sha256=inputs)


def run_tests():
    inputs = new_sources()
    result = subprocess.run([sys.executable, "-B", "-m", "unittest", *MODULES, "-v"],
                            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    check(result.returncode == 0, result.stdout[-3500:])
    check(inputs == new_sources(), "source changed during tests")
    (ROOT/LOG).write_text(result.stdout)
    summary = test_summary(result.stdout, inputs)
    (ROOT/SUMMARY).write_text(json.dumps(summary, indent=2)+"\n")
    print(summary["tests"], "focused tests passed in", summary["unittest_seconds"], "seconds")


def reviews():
    audit = read("results/one_run_frontiers_audit.json")
    text = "\n".join(" ".join(str(r[k]) for k in ("base", "period", "growth", "patterns", "visited"))
                     for r in audit["rows"])
    check(frontier.review(text) == audit and len(audit["rows"]) == 131, "one-run frontiers")
    catalogue = read("results/ordinary_catalog.json")
    check((catalogue["total"], catalogue["odd"], catalogue["witnesses"]) == (209, 72, 231),
          "ordinary catalogue")
    coded = read("results/coded_export.json")
    growth = read("results/growth_export.json")
    check(coded["lean_sha256"] == growth["sources"]["CodedLychrel.lean"], "arithmetic source")
    for p, value in growth["sources"].items():
        check(digest("formal/"+p) == value, p)
    for export, n, count in ((coded, 17, 3137), (growth, 5, 3451)):
        check(len(set(export["targets"])) == n and export["declarations_checked"] == count
              and export["axioms"] == ["propext", "Classical.choice", "Quot.sound"]
              and export["wrong_proof_rejected_by"] == ["leanchecker", "nanoda_bin"], "Lean export")
    suite = read("results/formal_suite.json")
    for p, value in suite["sources"].items():
        check(digest("formal/"+p) == value, p)
    modules = suite["modules"]
    check(len(modules) == 24 and len(set(sum(modules.values(), []))) == suite["targets"] == 179
          and suite["checker_sha256"] == digest("scripts/verify_formal_suite.py")
          and suite["declarations_checked"] == 6915 and suite["axioms"] == growth["axioms"]
          and suite["accepted_by"] == ["leanchecker", "nanoda_bin"]
          and {keys[-1] for keys in modules.values()} == set(suite["damaged_proofs_rejected_by_both"])
          and suite["missing_permission_rejected_by"] == ["nanoda_bin"], "joint proof report")
    seeds = read("results/catalogue_lean.json")
    for p, value in seeds["inputs"].items():
        check(digest(p) == value, p)
    batches = seeds["batches"]
    bases = [b for row in batches.values() for b in row["bases"]]
    check(len(batches) == 12 and sorted(bases) == [r["base"] for r in catalogue["entries"]]
          and seeds["seed_digits"] == sum(r["length"] for r in catalogue["entries"]) == 502329
          and seeds["axioms"] == suite["axioms"]
          and all(r["kernel_replay"] == suite["accepted_by"]
                  and r["wrong_proof_rejected_by_both"] in {"Catalogue.base"+str(b) for b in r["bases"]}
                  for r in batches.values()), "catalogue proof report")
    for name in ("growth_means", "temporal_center", "alternating_groups", "power_ancestors",
                 "entrance_tensor", "short_ancestors", "six_cuts", "entrance_times", "five_chains",
                 "inverse_interval"):
        for p, value in read("results/"+name+".json")["sources"].items():
            check(digest("scripts/"+p) == value, p)
    groups = read("results/alternating_groups.json")
    check(len(groups["rows"]) == 79 and len(groups["small"]) == 2
          and groups["coverage"]["excluded_classes"] == 199, "alternating bases")
    for name in ("native_scan_replay", "positive_steps", "atg_carry_cuts", "atg_entropy", "orbit_entropy"):
        for p, value in read("results/"+name+".json")["inputs"].items():
            source = "scripts/"+p if name == "atg_carry_cuts" else p
            check(digest(source) == value, source)
    times = read("results/entrance_times.json")
    short = read("results/short_ancestors.json")
    check(times["census"]["rows_by_width"] == short["census"]["class_totals_by_width"]
          and times["census"]["through"] == short["census"]["through"] == 2**20
          and len(times["controls"]) == len(short["controls"]) == 184, "inverse coverage")
    interval = read("results/inverse_interval.json")
    check(interval["first"] == 2 and interval["last"] == 2**20
          and interval["by_first_classes"] == times["census"]["first_by_width"]
          and interval["classes"] == sum(times["census"]["rows_by_width"]) == 23066610,
          "inverse engines")
    positive = read("results/positive_steps.json")
    check([r["stop_exclusive"] for r in positive["minima"]] == [22, 255]
          and positive["entrances"]["decimal_members"] == 921, "positive times")
    chains = read("results/five_chains.json")
    check(chains["through"] == 4096 and chains["carry_rows"] == 120823 and chains["extra"] == 18
          and chains["point_queries"] == 1956031 and chains["exhaustive_point_bases"] == list(range(2, 10)),
          "class and integer membership")
    return dict(ordinary_bases=209, odd_bases=72, listed_witnesses=231,
                one_run_cases=len(audit["rows"]), lean_targets=[17, 5, 179],
                declaration_counts_with_shared_dependencies=[3137, 3451, 6915],
                catalogue_seed_proofs=len(bases), catalogue_batches=len(batches),
                catalogue_digits=seeds["seed_digits"],
                limits=["No claim of priority. Global minima here are confined to base two "
                        "in both conventions and base four in the positive-time convention.",
                        "The finite search classes do not decide decimal 196.",
                        "Graph entropy estimates in floating point are diagnostic."])


def expected():
    check(__debug__, "checks require Python without -O")
    old = prior()
    tests = read(SUMMARY)
    check(tests == test_summary((ROOT/LOG).read_text(), new_sources()), "rerun focused tests")
    scope = reviews()
    names = inventory()-{MANIFEST}
    check(old <= names, "missing earlier source")
    additions = names-old
    check_text(additions | OVERVIEWS)
    for f in additions:
        if f.endswith((".lean", ".hpp")) or f == "CMakeLists.txt":
            check(not re.search(r"[ \t]+$", (ROOT/f).read_text(), re.M), f)
    subprocess.run(["git", "diff", "--check"], cwd=ROOT, check=True)
    count = preserve(read(BASELINE))
    check(count == 2532, "earlier bindings")
    return dict(status="ordinary_checkpoint_verified", baseline=BASELINE, baseline_sha256=REFERENCE,
                preserved_non_overview_direct_bindings=count,
                preserved_unique_non_overview_paths=len(old-OVERVIEWS),
                inherited_full_suite_rerun=False, focused_new_tests=tests["tests"],
                test_report=SUMMARY, test_report_sha256=digest(SUMMARY), scope=scope,
                inventory_size_excluding_this_manifest=len(names), new_files=sorted(additions),
                inherited_non_overview_files_sha256=hashes(old-OVERVIEWS),
                new_files_sha256=hashes(additions), overview_documents_sha256=hashes(OVERVIEWS),
                git_diff_check_passed=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--run-tests", action="store_true")
    mode.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.run_tests:
        run_tests()
    else:
        data = expected()
        if args.write:
            data["verified_at_utc"] = datetime.now(timezone.utc).isoformat()
            (ROOT/MANIFEST).write_text(json.dumps(data, indent=2)+"\n")
        else:
            saved = read(MANIFEST)
            datetime.fromisoformat(saved.pop("verified_at_utc"))
            check(saved == data, "working tree or test report differs from the checkpoint")
        print(data["status"], len(data["new_files"]), "new files,", digest(MANIFEST))
