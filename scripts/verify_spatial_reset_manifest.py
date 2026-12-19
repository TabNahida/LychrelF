"""Freshly rehash every final manifest binding without using audit caches."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'results/spatial_reset_checkpoint_verification.json'


def main():
    payload = (ROOT/MANIFEST).read_bytes()
    data = json.loads(payload)
    checked = []

    def binding(path, expected, location):
        assert isinstance(path, str) and re.fullmatch('[0-9a-f]{64}', expected), location
        actual = sha256((ROOT/path).read_bytes()).hexdigest()
        assert actual == expected, (location, path, expected, actual)
        checked.append((location, path))

    def visit(value, location=''):
        if isinstance(value, list):
            for i, child in enumerate(value):
                visit(child, location+str(i)+'/')
        elif isinstance(value, dict):
            for key, child in value.items():
                pointer = location+key
                if key.endswith('sha256') and isinstance(child, dict):
                    for path, expected in child.items():
                        binding(path, expected, pointer+'/'+path)
                elif key.endswith('_sha256') and isinstance(child, str):
                    binding(value[key[:-7]], child, pointer)
                elif isinstance(child, (dict, list)):
                    visit(child, pointer+'/')

    visit(data)
    audit = json.loads((ROOT/data['repository_audit']).read_text())
    assert set(data['overview_documents_sha256']) == {'README.md', 'docs/experiments.md'}
    snapshot = {**data['audited_non_overview_inputs_sha256'],
                **data['overview_documents_sha256']}
    assert not (set(data['audited_non_overview_inputs_sha256']) &
                set(data['overview_documents_sha256']))
    assert snapshot == audit['audited_files_sha256']
    inventory = set(subprocess.run(
        ['rg', '--files', '--hidden', '-g', '!.git', '-g', '!__pycache__'],
        cwd=ROOT, text=True, capture_output=True, check=True).stdout.splitlines())
    assert inventory - {MANIFEST, data['repository_audit']} == set(snapshot), \
        'Audited inventory changed after assembly'
    control = re.compile('[\x00-\x08\x0b-\x1f\x7f-\x9f\u200b-\u200f\u202a-\u202e\u2060-\u206f\ufeff]')
    non_english_script = re.compile('[\u0400-\u052f\u0590-\u08ff\u3040-\u30ff\u3400-\u9fff\uac00-\ud7af\uf900-\ufaff\U00020000-\U000323af]')

    def screen(value):
        if isinstance(value, str):
            assert not control.search(value)
            assert not any(match.group().isalpha() for match in non_english_script.finditer(value))
        elif isinstance(value, dict):
            for key, child in value.items():
                screen(key)
                screen(child)
        elif isinstance(value, list):
            for child in value:
                screen(child)

    for name in (MANIFEST, 'results/spatial_reset_repository_audit.json',
                 'results/spatial_reset_checkpoint_test_summary.json', 'results/spatial_reset_checkpoint_tests.log'):
        source = (ROOT/name).read_text()
        screen(source)
        assert not re.search(r'[ \t]+$', source, re.M), name
        if name.endswith('.json'):
            screen(json.loads(source))
    assert data['status'] == 'spatial_reset_checkpoint_verified'
    assert data['errors'] == [] and data['git_diff_check_passed']
    assert data['previous_checkpoint_preservation']['bindings_checked'] == 3606
    print(json.dumps({'status': 'independent_final_rehash_and_text_screen_passed',
                      'bindings_checked': len(checked),
                      'audited_input_bindings_checked': len(snapshot),
                      'audited_inventory_matches_current': True, 'manifest': MANIFEST,
                      'manifest_sha256': sha256(payload).hexdigest()}))


if __name__ == '__main__':
    main()
