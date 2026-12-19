"""Audit repository artifacts and source bindings for the composition checkpoint.

This checks syntax, local links, English text, whitespace, and current
certificate hashes. Mathematical validators and tests are separate commands.
"""

from pathlib import Path
import gzip, hashlib, json, re, subprocess, sys
sys.set_int_max_str_digits(0)
root=Path(__file__).resolve().parents[1]
errors=[]
json_count=gzip_count=jsonl_count=0
for path in sorted((root/'results').glob('*.json')):
    try: json.loads(path.read_text()); json_count+=1
    except Exception as e: errors.append([str(path.relative_to(root)),str(e)])
for path in sorted((root/'results').glob('*.json.gz')):
    try: json.loads(gzip.decompress(path.read_bytes())); gzip_count+=1
    except Exception as e: errors.append([str(path.relative_to(root)),str(e)])
for path in sorted((root/'results').glob('*.jsonl')):
    try:
        for line in path.read_text().splitlines(): json.loads(line)
        jsonl_count+=1
    except Exception as e: errors.append([str(path.relative_to(root)),str(e)])
md=[root/'README.md']+sorted((root/'docs').glob('*.md'))
py=sorted(p for directory in ('lychrelf','scripts','tests') for p in (root/directory).glob('*.py'))
links=0
for path in md+py:
    source=path.read_text()
    if re.search('[\u3400-\u9fff]',source): errors.append([str(path.relative_to(root)),'Chinese text'])
    for line_no,line in enumerate(source.splitlines(),1):
        if line.rstrip()!=line and not (path.name=='carry-and-modular-analysis.md' and line.endswith('\\ ')):
            errors.append([str(path.relative_to(root)),line_no,'trailing whitespace'])
    if path.suffix!='.md': continue
    source=re.sub(r'```.*?```','',source,flags=re.S)
    source=re.sub(r'`[^`]*`','',source,flags=re.S)
    source=re.sub(r'\$\$.*?\$\$|(?<!\\)\$[^$]*?\$','',source,flags=re.S)
    source=re.sub(r'\\\[.*?\\\]|\\\(.*?\\\)','',source,flags=re.S)
    for target in re.findall(r'\[[^\]]*\]\(([^)]*)\)',source,flags=re.S):
        target=target.strip().strip('<>')
        if not target or target.startswith('#') or re.match(r'[a-zA-Z]+:',target): continue
        target=target.split('#',1)[0]
        if not target: continue
        if not (path.parent/target).exists(): errors.append([str(path.relative_to(root)),target,'missing link'])
        links+=1
names=['shared_core_languages.json.gz','shared_core_language_validation.json','shared_core_language_review.json',
       'run_core_lifts.json','run_core_lift_validation.json','binary_minimum_growth_boundaries.json',
       'binary_minimum_growth_boundaries_validation.json','palindromic_forest_invariants.json',
       'one_digit_plateau_validation.json',
       'shared_core_grammar.json','shared_core_grammar_validation.json',
       'binary_temporal_boundaries.json','binary_temporal_boundaries_validation.json',
       'modular_carry_centering.json','modular_carry_centering_review.json',
       'reachable_plateau_carries.json','reachable_plateau_carry_validation.json',
       'universal_core_insertions.json','universal_core_insertion_validation.json','universal_core_insertion_review.json',
       'core_wrappers.json','core_wrapper_validation.json','core_wrapper_review.json',
       'shared_core_codec.json','shared_core_codec_validation.json','shared_core_codec_review.json','unary_core_closure.json',
       'binary_two_copy_boundaries.json.gz','raw_plateau_image_review.json',
       'raw_plateau_carry_depth_certificates.json.gz','raw_plateau_carry_depth.json','raw_plateau_carry_depth_validation.json','raw_plateau_carry_depth_review.json']
hash_checks=0
for name in names:
    path=root/'results'/name
    data=json.loads(gzip.decompress(path.read_bytes()) if name.endswith('.gz') else path.read_text())
    mappings=[data[k] for k in ('sources_sha256','validator_sources_sha256','source_sha256') if isinstance(data.get(k),dict)]
    for mapping in mappings:
        for filename,digest in mapping.items():
            actual=hashlib.sha256((root/filename).read_bytes()).hexdigest()
            if actual!=digest: errors.append([name,filename,'source hash mismatch'])
            hash_checks+=1
    if isinstance(data.get('certificate_sha256'),str) and 'certificate' in data:
        if hashlib.sha256((root/data['certificate']).read_bytes()).hexdigest()!=data['certificate_sha256']:
            errors.append([name,'certificate hash mismatch'])
        hash_checks+=1
    if isinstance(data.get('source_sha256'),str) and 'source' in data:
        if hashlib.sha256((root/data['source']).read_bytes()).hexdigest()!=data['source_sha256']:
            errors.append([name,'source archive hash mismatch'])
        hash_checks+=1
    if name=='run_core_lift_validation.json':
        if hashlib.sha256((root/'scripts/validate_run_core_lifts.py').read_bytes()).hexdigest()!=data['validator_sha256']:
            errors.append([name,'validator hash mismatch'])
        hash_checks+=1
for artifact, filename in (
    ('shared_core_grammar_validation.json','scripts/validate_shared_core_grammar.py'),
    ('binary_temporal_boundaries_validation.json','scripts/validate_binary_temporal_boundaries.py'),
    ('binary_two_copy_boundary_validation.json','scripts/validate_binary_two_copy_boundaries.py')):
    data=json.loads((root/'results'/artifact).read_text())
    if isinstance(data.get('validator_sha256'),str):
        if hashlib.sha256((root/filename).read_bytes()).hexdigest()!=data['validator_sha256']:
            errors.append([artifact,filename,'validator hash mismatch'])
        hash_checks+=1
for artifact, source in (
    ('binary_temporal_boundaries_validation.json','results/binary_temporal_boundaries.json'),
    ('binary_two_copy_boundary_validation.json','results/binary_two_copy_boundaries.json.gz'),
    ('binary_two_copy_boundary_summary.json','results/binary_two_copy_boundaries.json.gz')):
    data=json.loads((root/'results'/artifact).read_text())
    if hashlib.sha256((root/source).read_bytes()).hexdigest()!=data['source_sha256']:
        errors.append([artifact,source,'source artifact hash mismatch'])
    hash_checks+=1
explore=json.loads((root/'results/shared_core_language_exploration.json').read_text())
for key in ('raw_log','historical_script'):
    assert hashlib.sha256((root/explore[key]).read_bytes()).hexdigest()==explore[key+'_sha256']
    hash_checks+=1
assert hashlib.sha256((root/'results/shared_core_languages.json.gz').read_bytes()).hexdigest()==explore['current_shared_language_certificate_sha256']
hash_checks+=1
check=subprocess.run(['git','diff','--check'],cwd=root,capture_output=True,text=True)
if check.returncode: errors.append(['git diff --check',check.stdout,check.stderr])
new_sources=['scripts/classify_shared_core_languages.py','scripts/validate_shared_core_languages.py',
 'lychrelf/run_core_lifts.py','scripts/certify_run_core_lifts.py','scripts/validate_run_core_lifts.py',
 'lychrelf/binary_minimum_growth.py','scripts/certify_binary_minimum_growth.py','scripts/validate_binary_minimum_growth.py',
 'scripts/probe_palindromic_forest_invariants.py','lychrelf/one_digit_plateaus.py',
 'scripts/probe_one_digit_plateaus.py','scripts/validate_one_digit_plateaus.py',
 'tests/test_run_core_lifts.py','tests/test_shared_core_languages.py','tests/test_binary_minimum_growth.py',
 'tests/test_one_digit_plateaus.py',
 'scripts/certify_shared_core_grammar.py','scripts/validate_shared_core_grammar.py','tests/test_shared_core_grammar.py',
 'lychrelf/binary_temporal_boundary.py','scripts/certify_binary_temporal_boundaries.py',
 'scripts/validate_binary_temporal_boundaries.py','tests/test_binary_temporal_boundary.py',
 'scripts/probe_modular_carry_centering.py','lychrelf/radial_plateau.py',
 'scripts/probe_reachable_plateau_carries.py','scripts/validate_reachable_plateau_carries.py','tests/test_radial_plateau.py',
 'scripts/certify_universal_core_insertions.py','scripts/validate_universal_core_insertions.py','tests/test_universal_core_insertions.py','scripts/review_universal_core_insertions.py',
 'lychrelf/core_wrappers.py','scripts/certify_core_wrappers.py','scripts/validate_core_wrappers.py','tests/test_core_wrappers.py',
 'lychrelf/shared_core_codec.py','scripts/certify_shared_core_codec.py','scripts/validate_shared_core_codec.py',
 'scripts/audit_unary_core_closure.py','tests/test_shared_core_codec.py',
 'lychrelf/binary_temporal_quotient.py','scripts/certify_binary_two_copy_boundaries.py',
 'scripts/validate_binary_two_copy_boundaries.py','tests/test_binary_temporal_quotient.py',
 'lychrelf/raw_plateau_images.py','scripts/review_raw_plateau_images.py','tests/test_raw_plateau_images.py',
 'scripts/probe_raw_plateau_carry_depth.py','scripts/validate_raw_plateau_carry_depth.py',
 'scripts/audit_composition_checkpoint.py','tests/test_raw_plateau_carry_depth_certificate.py']
report={'json_files':json_count,'gzip_json_files':gzip_count,'jsonl_files':jsonl_count,
 'markdown_files':len(md),'python_files':len(py),'local_links':links,
 'current_source_hash_checks':hash_checks,'git_diff_check_passed':check.returncode==0,'errors':errors,
 'count_scope':'Files present at audit time; this report and the checkpoint manifest may be written afterward.',
 'link_scan_method':'Multiline Markdown links, excluding fenced/inline code and dollar/bracket-delimited LaTeX.',
 'current_implementation_sha256':{name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in new_sources}}
(root/'results/composition_repository_audit.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='current_implementation_sha256'}))
assert not errors
