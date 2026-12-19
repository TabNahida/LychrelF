#!/usr/bin/env python3
"""Save temporal-buffer proofs, or print separately scoped discovery diagnostics."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.temporal_plateau_buffers import build_certificate, temporal_graph

BOUND_FILES = (
    'docs/temporal-plateau-buffers.md', 'lychrelf/temporal_plateau_buffers.py',
    'scripts/certify_temporal_plateau_buffers.py', 'scripts/validate_temporal_plateau_buffers.py',
    'tests/test_temporal_plateau_buffers.py', 'results/even_core_checkpoint_verification.json',
    'lychrelf/stationary_plateau_buffers.py', 'lychrelf/binary_overflow_schedule.py',
    'scripts/validate_stationary_plateau_buffers.py', 'scripts/validate_binary_flexible_returns.py',
    'scripts/validate_binary_guarded_returns.py', 'docs/stationary-plateau-buffers.md',
    'docs/one-digit-plateaus.md',
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--diagnostics', action='store_true', help='print period 2..6 discovery graphs; do not write proof artifacts')
    args = parser.parse_args()
    if args.diagnostics:
        for period in range(2, 7):
            graph = temporal_graph(6, period)
            if graph['complete']:
                print(json.dumps({'period': period, 'status': 'complete', 'states': len(graph['states']),
                                  'edges': len(graph['edges']), 'cyclic_vertices': len(graph['cyclic_vertices']),
                                  'used_in_proof': period == 2}), flush=True)
            else:
                print(json.dumps({**graph, 'used_in_proof': False}), flush=True)
        return
    certificate = build_certificate()
    certificate['source_hashes'] = {name: sha256((ROOT/name).read_bytes()).hexdigest() for name in BOUND_FILES}
    path = ROOT/'results/temporal_plateau_buffers_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(certificate, separators=(',', ':'))+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': str(path.relative_to(ROOT)), 'base': 6,
                      'temporal_period': 3, 'losses': [2, 2, 3]}))


if __name__ == '__main__':
    main()
