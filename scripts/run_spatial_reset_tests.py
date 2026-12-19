"""Bind unchanged source and result-input bytes across the full regression."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time

root = Path(__file__).resolve().parents[1]
RUN_OUTPUTS = {
    'results/spatial_reset_checkpoint_tests.log',
    'results/spatial_reset_checkpoint_test_summary.json',
    'results/spatial_reset_repository_audit.json',
    'results/spatial_reset_checkpoint_verification.json',
}

def implementation():
    names = subprocess.run(['rg','--files','--hidden','-g','!.git','-g','!__pycache__','-g','*.py'], cwd=root, capture_output=True, text=True, check=True).stdout.splitlines()
    return {name: sha256((root/name).read_bytes()).hexdigest() for name in sorted(names)}
def auxiliary():
    names = sorted(path.relative_to(root) for path in (root/'scripts').glob('*.cpp'))
    return {str(name): sha256((root/name).read_bytes()).hexdigest() for name in names}
def result_inputs():
    names = subprocess.run(['rg', '--files', '--hidden', 'results'], cwd=root,
                           capture_output=True, text=True, check=True).stdout.splitlines()
    return {name: sha256((root/name).read_bytes()).hexdigest()
            for name in sorted(names) if name not in RUN_OUTPUTS}
before = implementation()
auxiliary_before = auxiliary()
inputs_before = result_inputs()
started = datetime.now(timezone.utc).isoformat()
clock = time.monotonic()
log = 'results/spatial_reset_checkpoint_tests.log'
with (root/log).open('w') as output:
    run = subprocess.run(['python3','-m','unittest','discover','-s','tests','-v'], cwd=root, stdout=output, stderr=subprocess.STDOUT)
elapsed = time.monotonic()-clock
after = implementation()
auxiliary_after = auxiliary()
inputs_after = result_inputs()
source = (root/log).read_text()
match = re.search(r'Ran (\d+) tests in ([0-9.]+)s', source)
assert run.returncode == 0 and match and source.rstrip().endswith('OK'), source[-4000:]
assert before == after, 'Python source bytes changed during the test run'
assert auxiliary_before == auxiliary_after, 'Auxiliary sources changed during the test run'
assert inputs_before == inputs_after, 'Result input bytes or inventory changed during the test run'
report = {
    'status':'full_suite_passed', 'command':'python3 -m unittest discover -s tests -v',
    'started_at_utc': started, 'exit_code': run.returncode,
    'tests_passed':int(match[1]), 'unittest_reported_seconds':float(match[2]),
    'wall_seconds':elapsed, 'log':log,
    'log_sha256':sha256((root/log).read_bytes()).hexdigest(),
    'tested_implementation_sha256':before, 'source_files_unchanged_during_test_run':True,
    'auxiliary_sources_sha256':auxiliary_before,
    'tested_result_inputs_sha256': inputs_before,
    'result_inputs_unchanged_during_test_run': True,
    'result_input_exclusions': sorted(RUN_OUTPUTS),
    'result_input_scope': 'All inventoried results files except the four current integration outputs; these include every certificate and independent validation report read by the suite.',
    'auxiliary_scope':'C++ source bytes are unchanged across this Python regression. Package documentation distinguishes independently checked computations from producer-only bounded scouts.',
}
(root/'results/spatial_reset_checkpoint_test_summary.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items()
                  if k not in ('tested_implementation_sha256', 'tested_result_inputs_sha256')}))
print('Tested Python files:',len(before))
print('Bound result inputs:', len(inputs_before))
