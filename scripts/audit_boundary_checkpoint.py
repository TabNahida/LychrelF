"""Audit recurrent interfaces, preserving all 1389 frozen interface bindings."""

import argparse
from hashlib import sha256
import json
import subprocess

import audit_interface_checkpoint as inherited

lattice = inherited.lattice
previous = inherited.previous
ROOT = previous.ROOT
OUTPUT = 'results/boundary_repository_audit.json'
CHECKPOINT = 'results/interface_checkpoint_verification.json'
CHECKPOINT_SHA = '1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc'
PACKAGES = ('compatible_center_returns', 'compatible_higher_periods', 'base26_recurrent_centers', 'odd_depth_transfer_invariants')
SCOUT_ARTIFACTS = ('compatible_base122_f_scout.jsonl',
                   'compatible_base122_broad_f_scout.jsonl')
NEW_ARTIFACTS = tuple(package+suffix for package in PACKAGES
                      for suffix in ('_certificate.json.gz', '_validation.json')) + ('compatible_center_returns_solver_probe.json',)

SEPARATE_TARGETS = {
    ('odd_depth_transfer_invariants_validation.json', 'certificate_sha256'):
        'results/odd_depth_transfer_invariants_certificate.json.gz',
}
INHERITED_MODULES = inherited.INHERITED_MODULES+(inherited,)




def preserve_interface(audit):
    """Preserve the pinned manifest without mutating a prior module's PREVIOUS."""
    if audit.digest(CHECKPOINT) != CHECKPOINT_SHA:
        audit.error(CHECKPOINT, 'pinned checkpoint SHA-256 mismatch')
    excluded = []
    before = sum(b['group'] == 'previous_manifest_preservation' for b in audit.bindings)

    def visit(obj, location=''):
        if not isinstance(obj, dict):
            return
        for key, value in obj.items():
            pointer = location+key
            if key.endswith('sha256') and isinstance(value, dict):
                for filename, expected in value.items():
                    if key == 'overview_documents_sha256' and filename in previous.OVERVIEW_EXCLUSIONS:
                        excluded.append(filename)
                    else:
                        audit.bind(CHECKPOINT, pointer+'/'+filename, filename, expected,
                                   'previous_manifest_preservation')
            elif key.endswith('_sha256') and isinstance(value, str):
                stem = key.removesuffix('_sha256')
                if isinstance(obj.get(stem), str):
                    audit.bind(CHECKPOINT, pointer, obj[stem], value, 'previous_manifest_preservation')
                else:
                    audit.error(CHECKPOINT, pointer, 'unresolved previous-manifest hash')
            elif isinstance(value, dict):
                visit(value, pointer+'/')

    visit(audit.artifact(CHECKPOINT))
    count = sum(b['group'] == 'previous_manifest_preservation' for b in audit.bindings)-before
    if count != 1389:
        audit.error(CHECKPOINT, 'expected 1389 frozen non-overview bindings', count)
    if set(excluded) != previous.OVERVIEW_EXCLUSIONS or len(excluded) != 2:
        audit.error(CHECKPOINT, 'unexpected overview exclusions', excluded)
    return {'manifest': CHECKPOINT, 'manifest_sha256': audit.digest(CHECKPOINT),
        'bindings_checked': count, 'intentionally_revised_overviews_excluded': sorted(excluded),
        'scope': 'All interface implementation, tested-source, proof, artifact, test-log, audit, and prerequisite bindings are unchanged; only README.md and docs/experiments.md are excluded.'}


def reconstructed_conic_checks(audit):
    """The helper input hashes describe generated text, not filesystem paths."""
    name = 'suffix_six_conics.json.gz'
    conic = audit.artifact(name)
    audit.mapping(name, 'sources_sha256', conic['sources_sha256'], 'additional_current_bindings')
    audit.bind(name, 'checkpoint_sha256', conic['checkpoint'], conic['checkpoint_sha256'],
               'additional_current_bindings')
    support = audit.artifact('suffix_six_support.json.gz')
    support_text = ''.join(f'{batch["parity"]} {d} {e} {bits[2:]}\n'
                           for batch in support['batches'] for d, e, bits in batch['rows'])
    anchor_text = ''.join(f'{row["parity"]} {row["d"]} {len(row["values"])}'
                          + ''.join(f' {target} {n}' for target, n in row['values'])+'\n'
                          for row in conic['signed_anchors'])
    for key, payload in (('support', support_text), ('anchors', anchor_text)):
        if sha256(payload.encode()).hexdigest() != conic['helper_input_sha256'][key]:
            audit.error(name, 'helper_input_sha256', key, 'payload mismatch')
        audit.counts['reconstructed_helper_input_hash_checks'] += 1


def current_source_checks(audit):
    # Imported modules are used only for helpers and registries. No old main()
    # is invoked, and the one temporarily extended registry is restored.
    original_targets = previous.SEPARATE_TARGETS
    merged = dict(original_targets)
    for module in INHERITED_MODULES:
        merged.update(module.SEPARATE_TARGETS)
    merged.update(SEPARATE_TARGETS)
    previous.SEPARATE_TARGETS = merged
    try:
        names = previous.old_source_checks(audit)+list(previous.NEW_ARTIFACTS)+list(lattice.CONSTRUCTIVE_ARTIFACTS)
        for module in INHERITED_MODULES:
            names.extend(module.NEW_ARTIFACTS)
        names.extend(NEW_ARTIFACTS)
        names = sorted(set(names))
        derived_graph = 'compatible_higher_periods_certificate.json.gz'
        previous.current_bindings(audit, [name for name in names
                                         if name not in ('suffix_six_conics.json.gz', derived_graph)])
        reconstructed_conic_checks(audit)
        # This hash describes canonical graph bytes rebuilt temporarily by two
        # engines, not a retained filesystem path. Its mathematical check is in
        # the independent package validator, whose certificate binding is checked
        # normally above. Preserve all actual file bindings here explicitly.
        graph = audit.artifact(derived_graph)
        audit.bind(derived_graph, 'checkpoint_sha256', graph['checkpoint'],
                   graph['checkpoint_sha256'], 'additional_current_bindings')
        binary_digest = graph['complete_graph_binary_sha256']
        if not isinstance(binary_digest, str) or len(binary_digest) != 64 or any(
                c not in '0123456789abcdef' for c in binary_digest):
            audit.error(derived_graph, 'invalid derived graph digest')
        if set(k for k in graph if k.endswith('_sha256')) != {
                'checkpoint_sha256', 'complete_graph_binary_sha256'}:
            audit.error(derived_graph, 'unhandled graph hash field')
        validation = audit.artifact('compatible_higher_periods_validation.json')
        if not validation.get('full_graph_reconstructed'):
            audit.error(derived_graph, 'full independent graph reconstruction is missing')
        audit.counts['derived_graph_digests_screened'] += 1
        source_hash_maps = {}
        for name in names:
            data = audit.artifact(name)
            if 'source_hashes' in data:
                if not isinstance(data['source_hashes'], dict):
                    audit.error(name, 'source_hashes', 'expected a file-to-hash mapping')
                    continue
                audit.mapping(name, 'source_hashes', data['source_hashes'], 'additional_current_bindings')
                source_hash_maps[name] = len(data['source_hashes'])
        for name in ('binary_zero_guard_certificate.json', 'binary_short_padding_certificate.json.gz',
                     'binary_waiting_language_probe.json', 'binary_guarded_returns_certificate.json.gz',
                     'binary_output_language_certificate.json.gz', 'binary_output_image_probe.json',
                     'binary_nfa_composition_probe.json', 'binary_backward_padding_certificate.json.gz',
                     'binary_waiting_absorption_certificate.json',
                     'plateau_backward_languages_certificate.json.gz',
                     'binary_waiting_half_rate_certificate.json.gz',
                     'binary_recovery_image_certificate.json.gz',
                     'plateau_boundary_termination_certificate.json.gz',
                     'plateau_forward_image_probe.json', 'binary_waiting_periods_certificate.json.gz',
                     'binary_waiting_periods_validation.json',
                     'binary_long_gap_reinjection_certificate.json.gz',
                     'odd_core_descent_certificate.json.gz', 'odd_core_descent_probe.json',
                     'stationary_plateau_buffers_certificate.json.gz',
                     'even_core_absorption_certificate.json.gz',
                     'stationary_base_family_certificate.json.gz',
                     'temporal_plateau_buffers_certificate.json.gz',
                     'quaternary_buffer_fronts_certificate.json.gz',
                     *(package+'_certificate.json.gz' for package in PACKAGES),
                     'odd_auxiliary_growth.json.gz', 'even_auxiliary_engine_crosscheck.json'):
            if not source_hash_maps.get(name):
                audit.error(name, 'new source_hashes mapping missing or empty')
        return source_hash_maps
    finally:
        previous.SEPARATE_TARGETS = original_targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only', action='store_true',
                        help='Run all checks without writing the new audit report.')
    args = parser.parse_args()
    audit, files = previous.Audit(), previous.repository_files()
    inherited_previous = previous.PREVIOUS
    inherited_targets = dict(previous.SEPARATE_TARGETS)
    audit.scan_files(files)
    source_hash_maps = current_source_checks(audit)
    for path in files:
        if path.suffix in ('.cpp', '.h', '.hpp'):
            source = path.read_text()
            audit.text(str(path.relative_to(ROOT)), source)
            audit.counts['auxiliary_source_files'] += 1
            audit.text_counts['files_checked'] += 1
            audit.text_counts['utf8_bytes_checked'] += len(source.encode())
    lattice.lifting.additional_checks(audit, files)
    lattice.excursion.seed_format_check(audit)
    preservation = preserve_interface(audit)
    if previous.PREVIOUS != inherited_previous or previous.SEPARATE_TARGETS != inherited_targets:
        audit.error('inherited audit module state', 'a previous manifest or binding registry was changed')
    diff = subprocess.run(['git', 'diff', '--check'], cwd=ROOT, capture_output=True, text=True)
    if diff.returncode:
        audit.error('git diff --check', diff.stdout, diff.stderr)
    implementations = [str(path.relative_to(ROOT)) for path in files if path.suffix == '.py']
    auxiliary = [str(path.relative_to(ROOT)) for path in files if path.suffix in ('.cpp', '.h', '.hpp')]
    audit_scripts = ['scripts/audit_context_checkpoint.py', 'scripts/audit_constructive_checkpoint.py']
    audit_scripts += ['scripts/'+module.__name__+'.py' for module in INHERITED_MODULES]
    audit_scripts.append('scripts/audit_boundary_checkpoint.py')
    report = {
        'status': 'boundary_repository_audit_passed' if not audit.errors else 'boundary_repository_audit_failed',
        **dict(audit.counts), 'text_checks': dict(audit.text_counts),
        'current_source_hash_checks': sum(b['group'] != 'previous_manifest_preservation' for b in audit.bindings),
        'previous_source_hash_checks_replayed': sum(b['group'] == 'previous_148' for b in audit.bindings),
        'additional_current_hash_checks': sum(b['group'] == 'additional_current_bindings' for b in audit.bindings),
        'previous_interface_manifest': preservation,
        'inherited_audit_module_globals_unchanged': previous.PREVIOUS == inherited_previous and previous.SEPARATE_TARGETS == inherited_targets,
        'source_hashes_maps_explicitly_checked': source_hash_maps,
        'current_implementation_sha256': {name: audit.digest(name) for name in implementations},
        'auxiliary_sources_sha256': {name: audit.digest(name) for name in auxiliary},
        'configuration_sha256': {name: audit.digest(name) for name in ('pyproject.toml', '.gitignore')},
        'new_artifacts_checked': list(NEW_ARTIFACTS+SCOUT_ARTIFACTS), 'binding_ledger': audit.bindings,
        'audited_files_sha256': {str(path.relative_to(ROOT)): audit.digest(str(path.relative_to(ROOT)))
                                for path in files if str(path.relative_to(ROOT)) not in (
                                    OUTPUT, 'results/boundary_checkpoint_verification.json')},
        'freshness_scope': 'Input hashes are recorded during audit checks, excluding this audit output and its final checkpoint output. Assembly freshly rehashes every inventoried input and rejects stale bytes or an altered inventory.',
        'git_diff_check_passed': diff.returncode == 0,
        'legacy_whitespace_exceptions': audit.legacy_whitespace_exceptions,
        'errors': audit.errors,
        'scope': 'File integrity, Python/JSON syntax, English-script/control/whitespace screening, local links, source bindings, reconstructed formula/helper hashes, compressed seed format, and 1389 frozen interface bindings. Mathematical proofs, independent validators, and tests remain separate evidence.',
        'inventory_method': 'rg --files --hidden, honoring .gitignore and excluding .git and __pycache__; all repository JSON/JSON.gz/JSONL artifacts in that inventory are parsed.',
        'text_scan_method': 'Markdown, Python, docs, auxiliary C++ and UTF-8 results text including decompressed JSON; escaped JSON strings are decoded before the inherited script/control screen. This is not a natural-language classifier.',
        'link_scan_method': 'Multiline Markdown local file links excluding code and LaTeX; URL escapes are decoded and file existence is checked, without validating heading anchors.',
        'audit_implementations_sha256': {name: audit.digest(name) for name in audit_scripts},
        'count_scope': 'Files present at audit time; this report and the final boundary checkpoint manifest may be created or regenerated afterward.',
    }
    if not args.check_only:
        (ROOT/OUTPUT).write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k: v for k, v in report.items()
                      if k not in ('current_implementation_sha256', 'binding_ledger')}, indent=2))
    if audit.errors:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
