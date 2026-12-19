"""Freeze the language continuation after independent validation and regression."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = "results/guard_checkpoint_verification.json"
OLD_SHA = "cd8bdb5f31f13395dd0383ea4e4a3b375356f410870701a67b03ce12314beae2"
AUDIT = "results/language_repository_audit.json"
TESTS = "results/language_checkpoint_test_summary.json"
OUTPUT = "results/language_checkpoint_verification.json"
PROOFS = (
    "docs/suffix-odd-multiplier-obstruction.md", "docs/joint-torus-square-lifts.md",
    "docs/binary-guarded-return-bounds.md", "docs/binary-output-language.md",
)
ARTIFACTS = (
    "results/suffix_odd_multiplier_obstruction.json",
    "results/suffix_odd_multiplier_obstruction_validation.json",
    "results/joint_torus_square_lifts.json",
    "results/joint_torus_square_lifts_validation.json",
    "results/binary_guarded_returns_certificate.json.gz",
    "results/binary_guarded_returns_validation.json",
    "results/binary_output_language_certificate.json.gz",
    "results/binary_output_language_validation.json",
    "results/binary_output_image_probe.json",
    "results/binary_nfa_composition_probe.json",
)
VALIDATORS = (
    (ARTIFACTS[1], "unshifted_odd_multiplier_obstruction_independently_verified"),
    (ARTIFACTS[3], "both_square_field_arithmetic_galois_counts_and_modular_witnesses_independently_verified"),
    (ARTIFACTS[5], "passed"),
    (ARTIFACTS[7], "passed"),
)


def read(name):
    return json.loads((ROOT / name).read_text())


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def without_hashes(value):
    """Copied summaries omit hashes; the complete source reports remain bound."""
    if isinstance(value, dict):
        return {key: without_hashes(item) for key, item in value.items()
                if not key.endswith("sha256") and key != "source_hashes"}
    if isinstance(value, list):
        return [without_hashes(item) for item in value]
    return value


def main():
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit["status"] == "language_repository_audit_passed" and not audit["errors"]
    assert audit["git_diff_check_passed"]
    assert audit["previous_guard_manifest"]["bindings_checked"] == 864
    assert set(audit["new_artifacts_checked"]) == {Path(name).name for name in ARTIFACTS}
    assert tests["status"] == "full_suite_passed" and tests["source_files_unchanged_during_test_run"]
    assert tests["tested_implementation_sha256"] == audit["current_implementation_sha256"]
    assert tests["auxiliary_sources_sha256"] == audit["auxiliary_sources_sha256"]
    assert digest(tests["log"]) == tests["log_sha256"]
    for field in ("current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256"):
        for name, expected in audit[field].items():
            assert digest(name) == expected, name
    validation = {}
    for name, status in VALIDATORS:
        result = read(name)
        assert result["status"] == status, name
        assert result["preserved_non_overview_bindings"] == 864, name
        validation[name] = without_hashes(result)
    image_validation = read(ARTIFACTS[7])
    assert image_validation["four_phase_candidate_disproved"]
    assert not image_validation["all_gap_padding_disproved"]
    assert [row["all_middle_return_bound"] for row in read(ARTIFACTS[5])["batches"]] == [9, 57]
    assert read(ARTIFACTS[3])["exact_filter_density"] == [213, 256]
    assert not read(ARTIFACTS[1])["new_all_index_seven_edge_exclusions"]
    probe, nfa_probe = read(ARTIFACTS[8]), read(ARTIFACTS[9])
    assert not probe["all_width_closure_asserted"]
    assert sum(row["image_words"] for row in probe["rows"]) == 26560
    assert sum(row["distinct_four_wait_outputs"] for row in probe["rows"]) == 3719
    assert not nfa_probe["candidate_language_inclusion_asserted"]
    assert len(nfa_probe["runs"]) == 2
    assert all(not row["complete"] and row["status"] == "product_state_cap"
               for row in nfa_probe["runs"])
    proof_names = set(old["proof_documents_sha256"]) | set(PROOFS)
    artifact_names = set(old["artifacts_sha256"]) | set(ARTIFACTS) | {
        OLD, "results/guard_repository_audit.json", "results/guard_checkpoint_tests.log",
        "results/guard_checkpoint_test_summary.json",
    }
    report = {
        "status": "language_checkpoint_verified",
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Research progress checkpoint. The continuing Lychrel exploration goal remains active.",
        **{field: audit[field] for field in (
            "current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256")},
        "full_test_suite": {key: value for key, value in tests.items() if key not in (
            "status", "tested_implementation_sha256", "auxiliary_sources_sha256", "source_files_unchanged_during_test_run")},
        "test_summary": TESTS, "test_summary_sha256": digest(TESTS),
        "tested_implementation_matches_current": True,
        "proof_documents_sha256": {name: digest(name) for name in sorted(proof_names)},
        "overview_documents_sha256": {name: digest(name) for name in ("README.md", "docs/experiments.md")},
        "artifacts_sha256": {name: digest(name) for name in sorted(artifact_names)},
        "repository_audit": AUDIT, "repository_audit_sha256": digest(AUDIT),
        "verification_script": "scripts/audit_language_checkpoint.py",
        "verification_script_sha256": digest("scripts/audit_language_checkpoint.py"),
        "previous_checkpoint": OLD, "previous_checkpoint_sha256": digest(OLD),
        "previous_checkpoint_preservation": audit["previous_guard_manifest"],
        "independent_validation_results": validation,
        "proved_results": [
            "The exact binary image I of L1 F0 L1 P1 is recognized at every finite width by a 429-state DFA with explicit center terminals. Intermediate reduced automata have 5, 47, and 107 states. The four-phase waiting-language closure is false: source 2068541/width21 yields I-middle 5029793/width23 and four-wait output 120842372/width27, rejected by all twelve required stripped-word image queries. The witness subsequently enters a proved infinite wait, so it does not disprove finite-reset zero padding.",
            "Every actual finite binary middle admits at most 9 consecutive completed visible width-seven returns with zero waits, and at most 57 with independently chosen waits in {0,1}. Guarded graphs and component-specific path budgets improve the prior 30/471 bounds. Every 58-return block has a gap at least 2; no arbitrary-gap exclusion or necessity of unbounded gaps is proved.",
            "Requiring both torus matrix coordinates to be squares gives a sufficient prime filter with exact natural rejection density 213/256, improving 25/32 by 13/256. Five independent square classes and two further independent lifts give a degree-256 Galois extension; a conjugacy-invariant Chebotarev count has 213 rejecting and 43 passing elements. This is the density of this filter, not of all forbidden primes.",
            "For canonical lengths 2 through 8, every rational linear factor arising from unshifted odd Lucas multiplication with multiplier ell>=3 is redundant: denominator 2 or 4 gives an already split column; larger denominators force the cubic case and already impossible modulo-three index progressions. The first unshifted odd-center doubling substitution t=2s gives a quartic that factors over Q only when the original quadratic splits. No new seven-edge all-index exclusion follows.",
        ],
        "conceptual_reviews": {
            "output_language": "Root and two separate reviewers checked paired encoding, growing two-bit centers, complete NFA/DFA equivalence, all twelve negative queries including 500 finite centers, exact waiting arithmetic, and E/W domain commutation. The initial last-four source is not asserted reachable through the original first sixteen phases.",
            "guarded_returns": "Root checked guard transfer, subset lifting, retention of all high carries, parent-component labels, finite-transient path costs, and small-width allowances. Independent full exterior arithmetic recomputes every new edge, with SCC and path-budget checks using separate algorithms.",
            "torus_square_lifts": "Root and a separate suffix researcher checked square-class independence over the full intermediate field, relative norms, shared dihedral reflection, exceptional-prime units, and the Frobenius predicate. Independent polynomial-basis arithmetic and a faithful permutation action verify the exact group count.",
            "odd_multipliers": "Root checked valuation-derived denominator bounds, Chebyshev numerator bounds, cubic integer-factor growth and modulo-three redundancy, and the quartic resolvent criterion. The independent validator uses binomial expansion, original recurrences, rational arithmetic, and frozen support.",
        },
        "bounded_observations_and_failed_routes": [
            "The output-image probe covers 26560 distinct I words at widths 3 through 26, corresponding to original input widths 1 through 24. It checks 3719 distinct four-wait outputs counted by width, and finds two closure failures; both enter proved infinite waits. These finite counts do not classify wider image languages or all waiting basins.",
            "Direct repeated determinization reaches 85836 subsets and a 6895-state DFA at the first waiting L0, then hits the unchanged 100000-subset cap at P1. Separate NFA-only composition, both unfiltered and E^3-filtered, exceeds the 100000 product-state cap at the second half of the third wait. All are explicitly incomplete representation attempts.",
            "Broader guarded gap sets {0,1,2} and {0,1,2,3} hit the unchanged 1000-candidate cap. Their incomplete probes establish no wider exclusion.",
            "The stronger square filter rejects 72 of 84 inherited small primes and 10 of 25 inherited large controls. The frozen generator test rejects 16 of those large controls. No new offset, base range, modular orbit, or integer rectangle is searched.",
            "At seven edges there are 44 rational odd-multiplier root records: 34 already split and 10 redundant cubic. The latter cover 353578 supported forms but remove no new complete columns; 204058308 forms remain unresolved. Four nonsplit quintic possibilities first appear at length 9, with support and digit feasibility unclassified.",
        ],
        "remaining_questions": [
            "Replace the disproved four-phase closure by a language including further normalized waiting cycles and their preimages, or prove arbitrary-gap zero padding directly for sources that eventually complete a finite reset.",
            "Develop representations that avoid the demonstrated waiting-image state growth while retaining exact finite centers and partial-operation domains.",
            "Find nonredundant all-index reductions for nonsplit seven-edge columns; the present negative result leaves shifted substitutions and higher-degree factors open.",
            "Extend joint integer-center structure beyond offset 16 or strengthen the uniform prime filter without confusing its density with a complete prime classification.",
            "Continue ordinary Lychrel constructions in other bases. This continuation claims no new ordinary family, decimal existence proof, or literature novelty.",
        ],
        "git_diff_check_passed": audit["git_diff_check_passed"], "errors": audit["errors"],
        "count_scope": "Audit inventory precedes final manifest. A separate independent final pass rehashes every binding and screens final artifact text.",
    }
    (ROOT / OUTPUT).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"manifest": OUTPUT, "tests": tests["tests_passed"],
                      "python_sources": len(audit["current_implementation_sha256"]),
                      "proof_documents": len(proof_names), "artifacts": len(artifact_names)}))


if __name__ == "__main__":
    main()
