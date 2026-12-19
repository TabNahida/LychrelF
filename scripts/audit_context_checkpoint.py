"""Audit the context checkpoint without rewriting the previous checkpoint.

This checks artifact syntax, repository text, local links, source/proof
bindings, and preservation of the composition manifest. Mathematical
validators and the full test suite remain separate verification steps.
Use --check-only for a preflight that does not write the final audit.
"""

import argparse
import ast
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote

sys.set_int_max_str_digits(0)
ROOT = Path(__file__).resolve().parents[1]
OUTPUT = "results/context_repository_audit.json"
PREVIOUS = "results/composition_checkpoint_verification.json"
OVERVIEW_EXCLUSIONS = {"README.md", "docs/experiments.md"}
HASH = re.compile(r"[0-9a-f]{64}\Z")
NON_ENGLISH_SCRIPT = re.compile(
    "[\u0400-\u052f\u0590-\u08ff\u3040-\u30ff\u3400-\u9fff"
    "\uac00-\ud7af\uf900-\ufaff\U00020000-\U000323af]")
CONTROL = re.compile(
    "[\x00-\x08\x0b-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e"
    "\u2060-\u206f\ufeff]")
TRAILING = re.compile(r"[ \t]+$", re.M)
JSON_STRING = re.compile(r'"(?:[^"\\]|\\.)*"')

NEW_ARTIFACTS = (
    "core_contexts.json", "core_context_validation.json", "core_context_review.json",
    "core_context_exploration.json", "core_constructor_obstructions.json.gz",
    "core_constructor_obstruction_validation.json", "binary_overflow_schedules.json.gz",
    "binary_overflow_schedule_validation.json", "binary_overflow_schedule_summary.json",
    "binary_overflow_schedule_exploration.json", "raw_plateau_acceptance.json",
    "raw_plateau_acceptance_certificates.json.gz", "raw_plateau_acceptance_validation.json",
    "base146_context_shell_families.json", "base146_context_shell_validation.json",
)

SEPARATE_TARGETS = {
    ("run_core_lift_validation.json", "validator_sha256"): "scripts/validate_run_core_lifts.py",
    ("shared_core_grammar_validation.json", "validator_sha256"): "scripts/validate_shared_core_grammar.py",
    ("binary_temporal_boundaries_validation.json", "validator_sha256"): "scripts/validate_binary_temporal_boundaries.py",
    ("binary_two_copy_boundary_validation.json", "validator_sha256"): "scripts/validate_binary_two_copy_boundaries.py",
    ("binary_temporal_boundaries_validation.json", "source_sha256"): "results/binary_temporal_boundaries.json",
    ("binary_two_copy_boundary_validation.json", "source_sha256"): "results/binary_two_copy_boundaries.json.gz",
    ("binary_two_copy_boundary_summary.json", "source_sha256"): "results/binary_two_copy_boundaries.json.gz",
    ("binary_overflow_schedule_validation.json", "certificate_sha256"): "results/binary_overflow_schedules.json.gz",
    ("binary_overflow_schedule_validation.json", "validator_sha256"): "scripts/validate_binary_overflow_schedules.py",
    ("shared_core_language_exploration.json", "current_shared_language_certificate_sha256"): "results/shared_core_languages.json.gz",
}


def repository_files():
    result = subprocess.run(["rg", "--files", "--hidden", "-g", "!.git", "-g", "!__pycache__"],
                            cwd=ROOT, text=True, capture_output=True, check=True)
    return sorted(ROOT/name for name in result.stdout.splitlines())


def read_json(path):
    raw = gzip.decompress(path.read_bytes()) if path.name.endswith(".json.gz") else path.read_bytes()
    return json.loads(raw)


class Audit:
    def __init__(self):
        self.errors, self.bindings, self.binding_keys = [], [], set()
        self.digest_cache, self.artifact_cache = {}, {}
        self.text_counts, self.counts = Counter(), Counter()
        self.legacy_whitespace_exceptions = []

    def error(self, *parts):
        self.errors.append(list(parts))

    def artifact(self, name):
        filename = name if name.startswith("results/") else "results/"+name
        if filename not in self.artifact_cache:
            try:
                self.artifact_cache[filename] = read_json(ROOT/filename)
            except Exception as error:
                self.error(filename, "cannot read artifact", str(error))
                self.artifact_cache[filename] = {}
        return self.artifact_cache[filename]

    def digest(self, filename):
        if filename not in self.digest_cache:
            try:
                self.digest_cache[filename] = hashlib.sha256((ROOT/filename).read_bytes()).hexdigest()
            except OSError as error:
                self.error(filename, "cannot hash file", str(error))
                return None
        return self.digest_cache[filename]

    def bind(self, artifact, field, filename, expected, group):
        key = (artifact, field, filename)
        if key in self.binding_keys:
            return
        self.binding_keys.add(key)
        self.bindings.append({"artifact": artifact, "field": field, "file": filename, "group": group})
        if not isinstance(filename, str) or not isinstance(expected, str) or not HASH.fullmatch(expected):
            self.error(artifact, field, "invalid source binding")
            return
        if self.digest(filename) != expected:
            self.error(artifact, field, filename, "SHA-256 mismatch")

    def mapping(self, artifact, field, values, group):
        for filename, expected in values.items():
            self.bind(artifact, field+"/"+filename, filename, expected, group)

    def text(self, filename, source, *, whitespace=True):
        for label, pattern in (("non-English script", NON_ENGLISH_SCRIPT), ("control character", CONTROL)):
            match = next((match for match in pattern.finditer(source)
                          if label != "non-English script" or match.group().isalpha()), None)
            if match:
                line = source.count("\n", 0, match.start())+1
                self.error(filename, line, label, "U+%04X" % ord(match.group()))
        if not whitespace:
            return
        for match in TRAILING.finditer(source):
            line = source.count("\n", 0, match.start())+1
            line_start = source.rfind("\n", 0, match.start())+1
            whole_line = source[line_start:match.end()]
            if filename == "docs/carry-and-modular-analysis.md" and whole_line.endswith("\\ "):
                self.legacy_whitespace_exceptions.append({"file": filename, "line": line,
                                                           "reason": "Preserved intentional LaTeX escaped space."})
            else:
                self.error(filename, line, "trailing whitespace")

    def links(self, filename, source):
        source = re.sub(r"```.*?```", "", source, flags=re.S)
        source = re.sub(r"`[^`]*`", "", source, flags=re.S)
        source = re.sub(r"\$\$.*?\$\$|(?<!\\)\$[^$]*?\$", "", source, flags=re.S)
        source = re.sub(r"\\\[.*?\\\]|\\\(.*?\\\)", "", source, flags=re.S)
        for target in re.findall(r"\[[^\]]*\]\(([^)]*)\)", source, flags=re.S):
            target = target.strip().strip("<>")
            if not target or target.startswith("#") or re.match(r"[a-zA-Z]+:", target):
                continue
            target = unquote(target.split("#", 1)[0])
            if not target:
                continue
            if not ((ROOT/filename).parent/target).exists():
                self.error(filename, target, "missing local link")
            self.counts["local_links"] += 1

    def scan_files(self, files):
        for path in files:
            filename = str(path.relative_to(ROOT))
            is_json = path.suffix == ".json" or path.name.endswith(".json.gz")
            is_jsonl = path.suffix == ".jsonl"
            is_text = path.suffix in (".md", ".py") or filename.startswith("docs/") or (
                filename.startswith("results/") and path.suffix in (".json", ".jsonl", ".log", ".txt"))
            if not (is_json or is_jsonl or is_text):
                continue
            try:
                raw = gzip.decompress(path.read_bytes()) if path.name.endswith(".json.gz") else path.read_bytes()
                source = raw.decode("utf-8")
                if is_json:
                    json.loads(source)
                    self.counts["gzip_json_files" if path.name.endswith(".gz") else "json_files"] += 1
                elif is_jsonl:
                    for line in source.splitlines():
                        json.loads(line)
                        self.counts["jsonl_records"] += 1
                    self.counts["jsonl_files"] += 1
                if path.suffix == ".py":
                    ast.parse(source, filename=filename)
                    self.counts["python_files"] += 1
                if path.suffix == ".md":
                    self.counts["markdown_files"] += 1
                    self.links(filename, source)
                self.text(filename, source)
                self.text_counts["files_checked"] += 1
                self.text_counts["utf8_bytes_checked"] += len(raw)
                # An ASCII JSON escape must not hide non-English/control text.
                if (is_json or is_jsonl) and "\\" in source:
                    for match in JSON_STRING.finditer(source):
                        token = match.group()
                        if "\\" in token:
                            self.text(filename+" (decoded JSON string)", json.loads(token), whitespace=False)
                            self.text_counts["escaped_json_strings_checked"] += 1
            except Exception as error:
                self.error(filename, "syntax or UTF-8 decoding failure", str(error))


def old_source_checks(audit):
    """Replay precisely the previous 148 checks without executing its writer."""
    tree = ast.parse((ROOT/"scripts/audit_composition_checkpoint.py").read_text())
    names = next(ast.literal_eval(node.value) for node in tree.body
                 if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "names"
                                                        for t in node.targets))
    for name in names:
        data = audit.artifact(name)
        for field in ("sources_sha256", "validator_sources_sha256", "source_sha256"):
            if isinstance(data.get(field), dict):
                audit.mapping(name, field, data[field], "previous_148")
        for field, path_key in (("certificate_sha256", "certificate"), ("source_sha256", "source")):
            if isinstance(data.get(field), str) and path_key in data:
                audit.bind(name, field, data[path_key], data[field], "previous_148")
        if name == "run_core_lift_validation.json":
            audit.bind(name, "validator_sha256", SEPARATE_TARGETS[(name, "validator_sha256")],
                       data["validator_sha256"], "previous_148")
    for name in ("shared_core_grammar_validation.json", "binary_temporal_boundaries_validation.json",
                 "binary_two_copy_boundary_validation.json"):
        data = audit.artifact(name)
        if isinstance(data.get("validator_sha256"), str):
            audit.bind(name, "validator_sha256", SEPARATE_TARGETS[(name, "validator_sha256")],
                       data["validator_sha256"], "previous_148")
    for name in ("binary_temporal_boundaries_validation.json", "binary_two_copy_boundary_validation.json",
                 "binary_two_copy_boundary_summary.json"):
        data = audit.artifact(name)
        audit.bind(name, "source_sha256", SEPARATE_TARGETS[(name, "source_sha256")],
                   data["source_sha256"], "previous_148")
    name = "shared_core_language_exploration.json"
    data = audit.artifact(name)
    for field in ("raw_log", "historical_script"):
        audit.bind(name, field+"_sha256", data[field], data[field+"_sha256"], "previous_148")
    field = "current_shared_language_certificate_sha256"
    audit.bind(name, field, SEPARATE_TARGETS[(name, field)], data[field], "previous_148")
    count = sum(item["group"] == "previous_148" for item in audit.bindings)
    if count != 148:
        audit.error("previous source bindings", "expected 148 checks", count)
    return names+["binary_two_copy_boundary_validation.json", "binary_two_copy_boundary_summary.json", name]


def current_bindings(audit, names):
    for name in sorted(set(names)):
        data = audit.artifact(name)
        for field, value in data.items():
            if not field.endswith("sha256"):
                continue
            if isinstance(value, dict):
                audit.mapping(name, field, value, "additional_current_bindings")
                continue
            if not isinstance(value, str):
                continue
            stem = field.removesuffix("_sha256")
            filename = data.get(stem)
            if isinstance(filename, str) and "\n" not in filename and (ROOT/filename).is_file():
                audit.bind(name, field, filename, value, "additional_current_bindings")
            elif (name, field) in SEPARATE_TARGETS:
                audit.bind(name, field, SEPARATE_TARGETS[(name, field)], value, "additional_current_bindings")
            elif isinstance(data.get(stem+"_source"), str):
                embedded = data[stem+"_source"]
                if "\n" in embedded:
                    actual = hashlib.sha256(embedded.encode()).hexdigest()
                    audit.counts["embedded_source_hash_checks"] += 1
                    if actual != value:
                        audit.error(name, field, "embedded source hash mismatch")
                else:
                    audit.bind(name, field, embedded, value, "additional_current_bindings")
            else:
                audit.error(name, field, "unresolved top-level SHA-256 binding")


def previous_manifest_checks(audit):
    data = audit.artifact(PREVIOUS)
    excluded = []

    def visit(obj, location=""):
        if not isinstance(obj, dict):
            return
        for key, value in obj.items():
            pointer = location+key
            if key.endswith("sha256") and isinstance(value, dict):
                for filename, expected in value.items():
                    if key == "overview_documents_sha256" and filename in OVERVIEW_EXCLUSIONS:
                        excluded.append(filename)
                    else:
                        audit.bind(PREVIOUS, pointer+"/"+filename, filename, expected,
                                   "previous_manifest_preservation")
            elif key.endswith("_sha256") and isinstance(value, str):
                stem = key.removesuffix("_sha256")
                if isinstance(obj.get(stem), str):
                    audit.bind(PREVIOUS, pointer, obj[stem], value, "previous_manifest_preservation")
                else:
                    audit.error(PREVIOUS, pointer, "unresolved previous-manifest hash")
            elif isinstance(value, dict):
                visit(value, pointer+"/")

    visit(data)
    if set(excluded) != OVERVIEW_EXCLUSIONS:
        audit.error(PREVIOUS, "unexpected overview exclusions", excluded)
    return {"manifest": PREVIOUS, "manifest_sha256": audit.digest(PREVIOUS),
            "bindings_checked": sum(b["group"] == "previous_manifest_preservation" for b in audit.bindings),
            "intentionally_revised_overviews_excluded": sorted(excluded),
            "scope": "All previous implementation, tested-source, proof, artifact, test-log, audit, and prerequisite-manifest bindings are unchanged. Only the two named overview hashes are excluded."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-only", action="store_true", help="Run a preflight without writing the audit artifact.")
    args = parser.parse_args()
    audit, files = Audit(), repository_files()
    audit.scan_files(files)
    old_names = old_source_checks(audit)
    current_bindings(audit, old_names+list(NEW_ARTIFACTS))
    previous = previous_manifest_checks(audit)
    diff = subprocess.run(["git", "diff", "--check"], cwd=ROOT, capture_output=True, text=True)
    if diff.returncode:
        audit.error("git diff --check", diff.stdout, diff.stderr)
    implementation = [str(path.relative_to(ROOT)) for path in files if path.suffix == ".py"]
    report = {
        "status": "context_repository_audit_passed" if not audit.errors else "context_repository_audit_failed",
        **dict(audit.counts), "text_checks": dict(audit.text_counts),
        "current_source_hash_checks": sum(b["group"] != "previous_manifest_preservation" for b in audit.bindings),
        "previous_source_hash_checks_replayed": sum(b["group"] == "previous_148" for b in audit.bindings),
        "additional_current_hash_checks": sum(b["group"] == "additional_current_bindings" for b in audit.bindings),
        "previous_composition_manifest": previous,
        "current_implementation_sha256": {name: audit.digest(name) for name in implementation},
        "configuration_sha256": {name: audit.digest(name) for name in ("pyproject.toml", ".gitignore")},
        "binding_ledger": audit.bindings,
        "git_diff_check_passed": diff.returncode == 0,
        "legacy_whitespace_exceptions": audit.legacy_whitespace_exceptions,
        "errors": audit.errors,
        "scope": "Repository file integrity, syntax, Unicode-script/control/whitespace screening, and local-link existence. Mathematical validation and tests are separate.",
        "inventory_method": "rg --files --hidden, honoring .gitignore and excluding .git and __pycache__; all repository JSON/JSON.gz/JSONL artifacts in that inventory are parsed.",
        "text_scan_method": "Markdown, Python, docs, and UTF-8 results text including decompressed JSON. Alphabetic characters in known non-English script ranges and hidden/control characters are rejected; Latin and mathematical Greek are allowed. Nonalphabetic numeral-rejection fixtures are preserved. Escaped JSON strings are decoded before screening. This is a script screen, not a general natural-language classifier.",
        "link_scan_method": "Multiline Markdown local file links excluding code and LaTeX; URL escapes are decoded and file existence is checked, without validating heading anchors.",
        "count_scope": "Files present at audit time. This report and the final context checkpoint manifest may be created afterward.",
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ("current_implementation_sha256", "binding_ledger")}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
