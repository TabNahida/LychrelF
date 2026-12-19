"""Produce exact output languages and a certified four-phase closure failure."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_output_language import build_certificate

SOURCES = ('lychrelf/binary_output_language.py', 'scripts/certify_binary_output_language.py',
           'scripts/validate_binary_output_language.py', 'tests/test_binary_output_language.py',
           'docs/binary-output-language.md', 'lychrelf/binary_short_padding.py',
           'lychrelf/binary_variable_returns.py', 'lychrelf/binary_waiting_loops.py',
           'results/guard_checkpoint_verification.json')


def main():
    data = build_certificate()
    data['source_hashes'] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in SOURCES}
    path = ROOT / 'results/binary_output_language_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, separators=(',', ':')) + '\n').encode(), mtime=0))
    print(json.dumps({'schema': data['schema'], 'image_automaton_states': len(data['stages'][-1]['automaton']['rows']),
                      'queries': len(data['queries']), 'negative_queries': sum(not row['accepted'] for row in data['queries']),
                      'subset_cap_diagnostic': data['subset_cap_diagnostic']}))


if __name__ == '__main__':
    main()
