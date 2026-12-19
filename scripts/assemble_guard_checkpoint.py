"""Freeze this research checkpoint only after all validation gates pass."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = "results/lattice_checkpoint_verification.json"
AUDIT = "results/guard_repository_audit.json"
TESTS = "results/guard_checkpoint_test_summary.json"
OUTPUT = "results/guard_checkpoint_verification.json"
PROOFS = ("docs/suffix-split-index-bounds.md", "docs/joint-galois-characters.md",
          "docs/binary-zero-guard-prefix.md", "docs/binary-short-wait-padding.md")
ARTIFACTS = ("results/suffix_seven_split_columns.json", "results/suffix_seven_split_columns_validation.json",
             "results/joint_galois_characters.json", "results/joint_galois_characters_validation.json",
             "results/binary_zero_guard_certificate.json", "results/binary_zero_guard_validation.json",
             "results/binary_short_padding_certificate.json.gz", "results/binary_short_padding_validation.json",
             "results/binary_waiting_language_probe.json")
VALIDATORS = (
    (ARTIFACTS[1], "seven_edge_split_column_exclusion_independently_verified"),
    (ARTIFACTS[3], "joint_character_field_arithmetic_and_galois_counts_independently_verified"),
    (ARTIFACTS[5], "passed"),
    (ARTIFACTS[7], "short_wait_all_width_padding_independently_verified"),
)


def read(name):
    return json.loads((ROOT / name).read_text())


def digest(name):
    return sha256((ROOT / name).read_bytes()).hexdigest()


def without_hashes(value):
    if isinstance(value, dict):
        return {key: without_hashes(item) for key, item in value.items()
                if not key.endswith("sha256") and key != "source_hashes"}
    if isinstance(value, list):
        return [without_hashes(item) for item in value]
    return value


def main():
    assert digest(OLD) == "3448517d3492e81e817cfc0089f34f0a8a03f533d7c839595e05fdac2ed3ad36"
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit["status"] == "guard_repository_audit_passed" and not audit["errors"]
    assert audit["git_diff_check_passed"]
    assert tests["status"] == "full_suite_passed" and tests["source_files_unchanged_during_test_run"]
    assert tests["tested_implementation_sha256"] == audit["current_implementation_sha256"]
    assert tests["auxiliary_sources_sha256"] == audit["auxiliary_sources_sha256"]
    for field in ("current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256"):
        for name, expected in audit[field].items():
            assert digest(name) == expected, name
    validation = {}
    for name, status in VALIDATORS:
        result = read(name)
        assert result["status"] == status, name
        validation[name] = without_hashes(result)
    probe = read(ARTIFACTS[-1])
    assert probe["rows"][-1]["status"] == "bounded_inclusion_only" and not probe["all_gap_padding_proved"]
    proof_names = set(old["proof_documents_sha256"]) | set(PROOFS)
    artifact_names = set(old["artifacts_sha256"]) | set(ARTIFACTS) | {
        OLD, "results/lattice_repository_audit.json", "results/lattice_checkpoint_tests.log",
        "results/lattice_checkpoint_test_summary.json"}
    report = {
        "status": "guard_checkpoint_verified", "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Research progress checkpoint. The continuing Lychrel exploration goal remains active.",
        **{field: audit[field] for field in ("current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256")},
        "full_test_suite": {key: value for key, value in tests.items() if key not in (
            "status", "tested_implementation_sha256", "auxiliary_sources_sha256", "source_files_unchanged_during_test_run")},
        "test_summary": TESTS, "test_summary_sha256": digest(TESTS),
        "tested_implementation_matches_current": True,
        "proof_documents_sha256": {name: digest(name) for name in sorted(proof_names)},
        "overview_documents_sha256": {name: digest(name) for name in ("README.md", "docs/experiments.md")},
        "artifacts_sha256": {name: digest(name) for name in sorted(artifact_names)},
        "repository_audit": AUDIT, "repository_audit_sha256": digest(AUDIT),
        "verification_script": "scripts/audit_guard_checkpoint.py",
        "verification_script_sha256": digest("scripts/audit_guard_checkpoint.py"),
        "previous_checkpoint": OLD, "previous_checkpoint_sha256": digest(OLD),
        "previous_checkpoint_preservation": audit["previous_lattice_manifest"],
        "independent_validation_results": validation,
        "proved_results": [
            "At every canonical suffix length k>=2, rationally split nonpositive columns have explicit all-index Lucas factor bounds. At seven edges all 48 split columns, containing 1400796 supported forms, have no valid integer centers at any base or index. The maximum derived index is 47; 52 arithmetic rows and 28 numeric pairs are completely rejected.",
            "A uniform sufficient quadratic-character filter for common C,D divisibility has exact natural prime density 25/32 outside eleven exceptional primes. Four independent square classes give a degree-32 Galois extension, and Chebotarev yields the density. The exact filter cannot be classified by any fixed residue modulus. This is not a classification or density assertion for all forbidden primes.",
            "For every finite binary W, a prefix starting from 000 W 000 and succeeding through phase 16 has high carry one at phase 17. Complement conjugacy and an endpoint invariant reduce the proof to a complete 285-state graph with 359 edges and no accepting finite center. Two zero pairs are insufficient.",
            "For each waiting count g=0,1,2,3, every finite middle realizing L1 F0 L1 P1 (L0 P1)^g L0 R1 Z0 F0 outputs 000 W 000. Exact finite-center rejection and separately checked small inputs prove the all-width statement. Every successful following prefix therefore has carry17 one.",
        ],
        "conceptual_reviews": {
            "split_columns": "Root checked phase shifts, both Lucas factorizations and positive norms, integer factor bounds including r=0, convex column bounds, grid congruences, and the distinction between derived bounds and numerical cutoffs. The independent validator reconstructs the original hierarchy, searches bases independently, and retains terminal merged edges.",
            "galois_characters": "Root and a separate binary-research reviewer checked square-class independence, the split semidirect product, ramification exceptions, matching branches, conjugacy invariance, exact Chebotarev count, and the cyclotomic-compositum noncongruence proof. No field or scope defect found.",
            "zero_guard": "Root and a separate Galois-research reviewer checked all first-seven width bounds including the empty word, complement domains, endpoint invariance, final L1 as a domain test, all free carries, append memory, exact center interfaces, and complete closure.",
            "short_padding": "Root and the split-column reviewer checked output-pair tracking, exact centers, small-input coverage, complete omitted-leaf checks, and honest retained-state resource accounting. A wording correction identifies K0 as one known two-cycle, not all infinite waiting behavior. The arbitrary-gap language implication is conditional on an unproved inclusion.",
        },
        "bounded_observations": [
            "The split theorem removes 1400796 of 205459104 nonpositive seven-edge forms. The remaining 204058308 forms and complete all-base seven-edge classification remain open.",
            "The quadratic filter replays 25 old large primes and 84 good primes below 500. It rejects 9 old examples, versus 16 for the stronger frozen generator test. No new offset exclusion is added.",
            "Dead-leaf pruning retains 349,2150,12308,56211 states for gaps0..3 and checks 2630,23810,214626,1393100 raw edges. Its 100000 cap counts retained nondead states; an 8192-entry row cache and no global dead-state set do not bound total process memory or total raw targets.",
            "The proposed four-phase waiting-language closure has no counterexample among 429 distinct outputs from initial widths2..18. Shorter closures fail. This is bounded evidence only; exact output-language automata with finite-center terminal words have not been constructed.",
        ],
        "remaining_questions": [
            "Prove or refute W^4(I) inclusion in the documented regular-language candidate, retaining exact finite-center outputs and all possible E-padding stripping counts.",
            "Find a similarly effective all-index reduction for the nonsplit seven-edge columns; integer-factor bounds do not automatically extend to irrational factors.",
            "Extend joint integer-center structure beyond offset16 or strengthen the uniform prime filter. The remaining quadrant is not classified.",
            "Continue other-base ordinary Lychrel constructions. This continuation claims no new ordinary family, decimal existence proof, or literature novelty.",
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
