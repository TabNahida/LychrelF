#!/usr/bin/env python3
"""Produce exact padding proofs and a bounded digit-array center-growth search."""
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.senary_center_dynamics import build_certificate
from scripts.validate_senary_center_dynamics import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA
from scripts.validate_binary_guarded_returns import preserve


def main():
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest() == CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text())) == 1068
    with tempfile.TemporaryDirectory(prefix='senary-center-growth-') as temporary:
        executable = str(Path(temporary)/'growth-search')
        subprocess.run(['g++', '-O2', '-std=c++17',
                        str(ROOT/'scripts/senary_center_growth_search.cpp'), '-o', executable], check=True)
        growth = json.loads(subprocess.check_output([executable, '8'], text=True))
    data = build_certificate(growth)
    data.update({'checkpoint': CHECKPOINT, 'checkpoint_sha256': CHECKPOINT_SHA,
                 'preserved_non_overview_bindings': 1068,
                 'source_hashes': {name: sha256((ROOT/name).read_bytes()).hexdigest()
                                   for name in sorted(BOUND_FILES)}})
    path = 'results/senary_center_dynamics_certificate.json.gz'
    (ROOT/path).write_bytes(gzip.compress((json.dumps(data, indent=2)+'\n').encode(), mtime=0))
    print(json.dumps({'certificate': path, 'certificate_sha256': sha256((ROOT/path).read_bytes()).hexdigest(),
                      'schema': data['schema'], 'padding_controls': data['padding_controls']['exhaustive_total'],
                      'growth_inputs': sum(row['centers'] for row in growth['rows']),
                      'growth_edges': sum(row['growth_edges'] for row in growth['rows'])}))


if __name__ == '__main__':
    main()
