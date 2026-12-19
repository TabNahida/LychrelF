"""Certify arbitrary finite-wait recovery guards by exact preimages."""
import gzip
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.binary_backward_padding import build_certificate

SOURCES = (
    'lychrelf/binary_backward_padding.py', 'scripts/certify_binary_backward_padding.py',
    'scripts/validate_binary_backward_padding.py', 'tests/test_binary_backward_padding.py',
    'docs/binary-backward-padding.md', 'lychrelf/binary_output_language.py',
    'scripts/validate_binary_output_language.py', 'results/binary_output_language_certificate.json.gz',
    'results/binary_output_language_validation.json', 'results/language_checkpoint_verification.json',
)


def main():
    data = build_certificate()
    data['source_hashes'] = {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in SOURCES}
    path = ROOT / 'results/binary_backward_padding_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data, separators=(',', ':')) + '\n').encode(), mtime=0))
    print(json.dumps({'reduced_preimage_states': [stage['counts']['reduced'] for stage in data['backward_stages']],
                      'short_gap_product_states': [len(row['product']['states']) for row in data['short_gap_intersections_with_I']],
                      'arbitrary_finite_wait_padding_after_I_proved': True}))


if __name__ == '__main__':
    main()
