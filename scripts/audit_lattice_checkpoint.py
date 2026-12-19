"""Audit seven-edge support, joint annihilators, and actual binary reinjection.

Earlier evidence remains frozen apart from README and the chronological
experiment log. Mathematical validation and the full test suite are separate.
"""

import argparse
from hashlib import sha256
import json
import subprocess

import audit_context_checkpoint as previous
import audit_structural_checkpoint as structural
import audit_parametric_checkpoint as parametric
import audit_arithmetic_checkpoint as arithmetic
import audit_lifting_checkpoint as lifting
import audit_excursion_checkpoint as excursion
import audit_acceleration_checkpoint as acceleration
import audit_obstruction_checkpoint as obstruction
import audit_nondegeneracy_checkpoint as nondegeneracy
import audit_sieve_checkpoint as sieve
import audit_frontier_checkpoint as frontier
import audit_extension_checkpoint as extension
import audit_resolution_checkpoint as resolution
from audit_constructive_checkpoint import NEW_ARTIFACTS as CONSTRUCTIVE_ARTIFACTS

ROOT = previous.ROOT
OUTPUT = "results/lattice_repository_audit.json"
NEW_ARTIFACTS = (
    "dyadic_seven_numeric.json.gz", "dyadic_seven_numeric_validation.json",
    "suffix_seven_support.json.gz", "suffix_seven_support_validation.json",
    "joint_torus_annihilators.json", "joint_torus_annihilators_validation.json",
    "binary_reinjection_structure_certificate.json", "binary_reinjection_structure_validation.json",
)
SEPARATE_TARGETS = {
    ("binary_reinjection_structure_validation.json", "certificate_sha256"):
        "results/binary_reinjection_structure_certificate.json",
}



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true")
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    audit.scan_files(files)
    for module in (structural, parametric, arithmetic, lifting, excursion, acceleration, obstruction, nondegeneracy, sieve, frontier, extension, resolution):
        previous.SEPARATE_TARGETS.update(module.SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS.update(SEPARATE_TARGETS)
    names = previous.old_source_checks(audit)+list(previous.NEW_ARTIFACTS)+list(CONSTRUCTIVE_ARTIFACTS)
    for module in (structural, parametric, arithmetic, lifting, excursion, acceleration, obstruction, nondegeneracy, sieve, frontier, extension, resolution):
        names += list(module.NEW_ARTIFACTS)
    previous.current_bindings(audit, [name for name in names+list(NEW_ARTIFACTS)
                                    if name != "suffix_six_conics.json.gz"])
    conic = audit.artifact("suffix_six_conics.json.gz")
    audit.mapping("suffix_six_conics.json.gz", "sources_sha256", conic["sources_sha256"],
                  "additional_current_bindings")
    audit.bind("suffix_six_conics.json.gz", "checkpoint_sha256", conic["checkpoint"],
               conic["checkpoint_sha256"], "additional_current_bindings")
    support = audit.artifact("suffix_six_support.json.gz")
    helper_support = "".join(f'{batch["parity"]} {d} {e} {bits[2:]}\n'
                             for batch in support["batches"] for d, e, bits in batch["rows"])
    helper_anchors = "".join(f'{row["parity"]} {row["d"]} {len(row["values"])}'
                             +"".join(f" {target} {n}" for target, n in row["values"])+"\n"
                             for row in conic["signed_anchors"])
    for key, payload in (("support", helper_support), ("anchors", helper_anchors)):
        if sha256(payload.encode()).hexdigest() != conic["helper_input_sha256"][key]:
            audit.error("suffix_six_conics.json.gz", "helper_input_sha256", key, "payload mismatch")
        audit.counts["reconstructed_helper_input_hash_checks"] += 1
    certificate = audit.artifact("binary_middle_recurrence_certificate.json")
    audit.mapping("binary_middle_recurrence_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_variable_returns_certificate.json")
    audit.mapping("binary_variable_returns_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_waiting_loops_certificate.json")
    audit.mapping("binary_waiting_loops_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_completed_returns_certificate.json")
    audit.mapping("binary_completed_returns_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_flexible_returns_certificate.json.gz")
    audit.mapping("binary_flexible_returns_certificate.json.gz", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_return_carry_language_certificate.json")
    audit.mapping("binary_return_carry_language_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    certificate = audit.artifact("binary_reinjection_structure_certificate.json")
    audit.mapping("binary_reinjection_structure_certificate.json", "source_hashes",
                  certificate["source_hashes"], "additional_current_bindings")
    for path in files:
        if path.suffix in (".cpp", ".h", ".hpp"):
            source = path.read_text()
            audit.text(str(path.relative_to(ROOT)), source)
            audit.counts["auxiliary_source_files"] += 1
            audit.text_counts["files_checked"] += 1
            audit.text_counts["utf8_bytes_checked"] += len(source.encode())
    lifting.additional_checks(audit, files)
    excursion.seed_format_check(audit)
    previous.PREVIOUS = "results/resolution_checkpoint_verification.json"
    preservation = previous.previous_manifest_checks(audit)
    if preservation["bindings_checked"] != 801:
        audit.error("previous resolution manifest", "expected 801 frozen bindings", preservation)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT,
                          capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "lattice_repository_audit_passed" if not audit.errors else "lattice_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_resolution_manifest": preservation,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "auxiliary_sources_sha256": {str(path.relative_to(ROOT)): audit.digest(str(path.relative_to(ROOT)))
                                     for path in files if path.suffix in (".cpp", ".h", ".hpp")},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "new_artifacts_checked": list(NEW_ARTIFACTS), "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "File integrity, Python/JSON syntax, English-script/control/whitespace screening, local links, reconstructed formula hashes, prior compressed seed format, and preservation of 801 frozen bindings; auxiliary C++ sources are screened and bound. Mathematical proofs, independent validators, and tests remain separate evidence.",
        "audit_implementations_sha256": {name: audit.digest(name) for name in (
            "scripts/audit_context_checkpoint.py", "scripts/audit_constructive_checkpoint.py",
            "scripts/audit_structural_checkpoint.py", "scripts/audit_parametric_checkpoint.py",
            "scripts/audit_arithmetic_checkpoint.py", "scripts/audit_lifting_checkpoint.py",
            "scripts/audit_excursion_checkpoint.py", "scripts/audit_acceleration_checkpoint.py",
            "scripts/audit_obstruction_checkpoint.py", "scripts/audit_nondegeneracy_checkpoint.py", "scripts/audit_sieve_checkpoint.py", "scripts/audit_frontier_checkpoint.py", "scripts/audit_extension_checkpoint.py", "scripts/audit_resolution_checkpoint.py", "scripts/audit_lattice_checkpoint.py")},
        "count_scope": "Files present at audit time; the final lattice manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
