"""Freeze the padding continuation after validation, regression, and a fresh audit."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = "results/language_checkpoint_verification.json"
OLD_SHA = "3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444"
AUDIT = "results/padding_repository_audit.json"
TESTS = "results/padding_checkpoint_test_summary.json"
OUTPUT = "results/padding_checkpoint_verification.json"
PROOFS = (
    "docs/binary-backward-padding.md", "docs/binary-waiting-absorption.md",
    "docs/binary-waiting-attractor.md", "docs/suffix-shifted-factor-obstruction.md",
)
ARTIFACTS = (
    "results/binary_backward_padding_certificate.json.gz", "results/binary_backward_padding_validation.json",
    "results/binary_waiting_absorption_certificate.json", "results/binary_waiting_absorption_validation.json",
    "results/binary_waiting_attractor_certificate.json", "results/binary_waiting_attractor_validation.json",
    "results/suffix_shifted_factors.json", "results/suffix_shifted_factors_validation.json",
)
VALIDATORS = (
    (ARTIFACTS[1], "passed"),
    (ARTIFACTS[3], "universal_three_wait_absorption_independently_verified"),
    (ARTIFACTS[5], "two_cycle_waiting_language_independently_verified"),
    (ARTIFACTS[7], "shifted_scalar_factor_obstruction_independently_verified"),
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
    assert digest(OLD) == OLD_SHA
    old, audit, tests = map(read, (OLD, AUDIT, TESTS))
    assert audit["status"] == "padding_repository_audit_passed" and not audit["errors"]
    assert audit["git_diff_check_passed"]
    assert audit["previous_language_manifest"]["bindings_checked"] == 901
    assert set(audit["new_artifacts_checked"]) == {Path(name).name for name in ARTIFACTS}
    assert tests["status"] == "full_suite_passed" and tests["source_files_unchanged_during_test_run"]
    assert tests["tested_implementation_sha256"] == audit["current_implementation_sha256"]
    assert tests["auxiliary_sources_sha256"] == audit["auxiliary_sources_sha256"]
    assert digest(tests["log"]) == tests["log_sha256"]
    # Preserve the audit's exact evidence bytes, not merely a passing status.
    # This includes the old checkpoint, producer/validator bindings, proofs,
    # and overview files, so a stale audit cannot bless newly changed inputs.
    snapshot = audit["audited_files_sha256"]
    assert set(PROOFS + ARTIFACTS + (OLD, TESTS, "README.md", "docs/experiments.md")) <= set(snapshot)
    for name, expected in snapshot.items():
        assert digest(name) == expected, ("stale audit", name)
    for field in ("current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256"):
        for name, expected in audit[field].items():
            assert digest(name) == expected, name
    validation = {}
    for name, status in VALIDATORS:
        result = read(name)
        assert result["status"] == status and result["preserved_non_overview_bindings"] == 901
        validation[name] = without_hashes(result)
    backward = read(ARTIFACTS[1])
    assert backward["universal_three_wait_recovery_padding_proved"]
    assert backward["arbitrary_finite_wait_padding_after_I_proved"]
    assert not backward["arbitrary_wait_infinite_return_exclusion_asserted"]
    assert read(ARTIFACTS[3])["carry_graph"]["reachable_states"] == 16
    assert read(ARTIFACTS[5])["counts"]["dfa_states"] == 48
    assert not read(ARTIFACTS[5])["all_infinite_waits_classified"]
    assert read(ARTIFACTS[7])["newly_excluded_all_index_forms"] == 0
    proof_names = set(old["proof_documents_sha256"]) | set(PROOFS)
    artifact_names = set(old["artifacts_sha256"]) | set(ARTIFACTS) | {
        OLD, "results/language_repository_audit.json", "results/language_checkpoint_tests.log",
        "results/language_checkpoint_test_summary.json",
    }
    report = {
        "status": "padding_checkpoint_verified",
        "verified_at_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "Research progress checkpoint. The continuing Lychrel exploration goal remains active.",
        **{field: audit[field] for field in (
            "current_implementation_sha256", "auxiliary_sources_sha256", "configuration_sha256")},
        "full_test_suite": {key: value for key, value in tests.items() if key not in (
            "status", "tested_implementation_sha256", "auxiliary_sources_sha256", "source_files_unchanged_during_test_run")},
        "test_summary": TESTS, "test_summary_sha256": digest(TESTS),
        "tested_implementation_matches_current": True,
        "audited_input_bytes_rechecked_at_assembly": len(snapshot),
        "proof_documents_sha256": {name: digest(name) for name in sorted(proof_names)},
        "overview_documents_sha256": {name: digest(name) for name in ("README.md", "docs/experiments.md")},
        "artifacts_sha256": {name: digest(name) for name in sorted(artifact_names)},
        "repository_audit": AUDIT, "repository_audit_sha256": digest(AUDIT),
        "verification_script": "scripts/audit_padding_checkpoint.py",
        "verification_script_sha256": digest("scripts/audit_padding_checkpoint.py"),
        "previous_checkpoint": OLD, "previous_checkpoint_sha256": digest(OLD),
        "previous_checkpoint_preservation": audit["previous_language_manifest"],
        "independent_validation_results": validation,
        "proved_results": [
            "Every defined W^3 S on an arbitrary finite binary middle outputs three disjoint zero guards, where W=L0 P1 and S=L0 R1 Z0 F0. Exact unsafe-output preimages have 28,111,251 states and then become empty. Three complete products of sizes 15,17,18 handle short gaps from the exact prefix image I. Thus every completed visible return has three zero guards for every finite waiting count, and its next successful prefix has carry 17 one.",
            "Every three successful binary waiting loops absorb an E(M)=1 M 0 pair. A complete 16-state graph with 10 input-labelled edges and 48 rejected centers proves the universal lemma; two loops are insufficient. Exact domain commutation gives p(W^g(M))>=p(M)+floor(g/3). Together with the independent recovery theorem, every defined W^g S(M), g>=3, has at least p(M)+floor(g/3)+2 zero guards. Completed visible returns therefore have at least max(3,floor(g/3)+2) guards.",
            "All normalized binary middles satisfying W^2(M)=E(M) form an exact folded language recognized by a minimal 48-state partial DFA, or 49 states including sink. Two independent seven-pair loops prove at least 2^r different normalized two-cycles with a member of width 14r+3. All padded representatives and their defined waiting preimages are sufficient infinite-wait sets; not every infinite wait is classified.",
            "For nonsplit canonical suffix columns, every irreducible rational factor of each covered shifted scalar Lucas eliminant has even degree, at every suffix length, positive multiplier, and fixed integer shift. The covered cases are odd-U with nonzero shift, even-U with every shift, and V with every multiplier and shift. A completed-square identity embeds the original quadratic discriminant field in each root field. The unshifted odd-U exception is essential.",
        ],
        "conceptual_reviews": {
            "backward_padding": "Root reviewed exact domain carries, inverse composition order, growing two-bit center encoding, the unsafe short-word language, complete NFA/DFA equivalence, I intersections, and the last-three-waits reduction. The universal theorem needs no preceding image condition; the short-gap cases do. Threshold sharpness and nonvacuity are whole-integer controls.",
            "absorption_and_growth": "Root checked all sixteen states and finite centers, the small-input exception, E-domain induction, the exact failed stronger image invariant, and the quantitative corollary using an independently proved recovery theorem. A separate arithmetic implementation replays every carry choice and full-integer control; no eventual-periodicity conclusion is inferred.",
            "two_cycle_language": "Root checked normalized endpoint reduction, width-parity balance, core conjugacy, the staggered-to-standard encoding and both center parities, exact branch-loop unfolding, and distinct-cycle counting. Independent column enumeration verifies all carries, full language equivalence, and minimality including sink.",
            "shifted_factors": "Root reviewed normalized Lucas coordinates at signed indices, the non-root-of-unity argument, both undivided eliminants, their discriminants, and the quadratic-subfield tower-law proof. Zero shift in the odd-U case is retained as an essential countercontrol; higher even-degree factors remain possible.",
        },
        "bounded_observations_and_failed_routes": [
            "The absorption validator replays all 8191 initial middles through width12 for up to12 waits: 16947 successful prefixes and608 finite reset controls after at least3 waits. A separate width15/30-wait exploratory scan suggests a stronger half-rate bound; no universal half-rate theorem is claimed.",
            "The stronger inclusion W^3(all) subset E(W(all)) is false: 65/7 maps through163/8 and383/9 to1018/10=E(253/8). Complete checking of all128 possible width7 one-wait predecessors rejects253/8. A universal forward-image attempt also reaches the unchanged100000-subset cap; neither failed route is used in the proof.",
            "The backward validator replays32 ordinary integer additions for sharpness and nonvacuity. The two-cycle validator checks8191 short inputs,264 branching controls,852 full-integer four-step controls, and1176 DFA state-pair distinctions. These finite controls supplement complete language proofs.",
            "The scalar-factor validator checks6 formal multivariate identities,9 multiplier families,9 signed shifts,486 exact additions,6 undivided eliminants,36 auxiliary discriminants, and the required split and nonsplit controls. No new seven-edge form is excluded;204058308 remain unresolved.",
        ],
        "remaining_questions": [
            "Use all-gap output guards, the now-forced prefix carry, and quantitative guard growth to analyze actual infinitely many completed returns without replacing exact finite centers by free-carry boundary cycles.",
            "Determine which waiting preimages reach the complete two-cycle target, whether longer normalized cycles or unbounded aperiodic middles occur, and whether the observed stronger padding rate has a universal proof.",
            "Transfer the exact inverse-language method and failure-event reduction to other bases, retaining operation domains, carries, and finite centers.",
            "Seek effective higher-degree or other-coordinate arithmetic reductions for nonsplit suffix columns; shifted scalar linear factors are now ruled out in the documented scope.",
            "Continue ordinary Lychrel constructions in other bases. This checkpoint claims no new ordinary existence theorem, decimal proof, or literature novelty.",
        ],
        "git_diff_check_passed": audit["git_diff_check_passed"], "errors": audit["errors"],
        "count_scope": "Audit inventory precedes final manifest. A separate final pass replays old and current bindings, rehashes every manifest binding, and screens final artifact text.",
    }
    (ROOT / OUTPUT).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"manifest": OUTPUT, "tests": tests["tests_passed"],
                      "python_sources": len(audit["current_implementation_sha256"]),
                      "proof_documents": len(proof_names), "artifacts": len(artifact_names)}))


if __name__ == "__main__":
    main()
