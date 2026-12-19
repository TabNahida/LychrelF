"""Freshly rehash every final manifest binding without using audit caches."""
from hashlib import sha256
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = 'results/center_padding_checkpoint_verification.json'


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

    for name in (MANIFEST, 'results/center_padding_repository_audit.json',
                 'results/center_padding_checkpoint_test_summary.json', 'results/center_padding_checkpoint_tests.log'):
        source = (ROOT/name).read_text()
        screen(source)
        assert not re.search(r'[ \t]+$', source, re.M), name
        if name.endswith('.json'):
            screen(json.loads(source))
    assert data['status'] == 'center_padding_checkpoint_verified'
    assert data['errors'] == [] and data['git_diff_check_passed']
    assert data['previous_checkpoint_preservation']['bindings_checked'] == 1105
    print(json.dumps({'status': 'independent_final_rehash_and_text_screen_passed',
                      'bindings_checked': len(checked), 'manifest': MANIFEST,
                      'manifest_sha256': sha256(payload).hexdigest()}))


if __name__ == '__main__':
    main()
