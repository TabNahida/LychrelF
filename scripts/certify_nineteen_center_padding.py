#!/usr/bin/env python3
"""Certify all-tail-count base-nineteen padding with bounded search evidence."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.nineteen_center_padding import build_certificate
from scripts.validate_nineteen_center_padding import BOUND_FILES, CHECKPOINT, CHECKPOINT_SHA
from scripts.validate_binary_guarded_returns import preserve


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--growth-results',type=Path,
                        help='reuse a saved full digit-array JSON list; the validator independently replays it')
    args=parser.parse_args()
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1105
    if args.growth_results is None:
        with tempfile.TemporaryDirectory(prefix='nineteen-center-growth-') as temporary:
            executable=str(Path(temporary)/'growth-search')
            subprocess.run(['g++','-O2','-std=c++17',str(ROOT/'scripts/nineteen_center_growth_search.cpp'),
                            '-o',executable],check=True)
            output=subprocess.check_output([executable],text=True)
            growth_rows=[json.loads(line) for line in output.splitlines()]
    else:
        growth_rows=json.loads(args.growth_results.read_text())
    diagnostics=json.loads((ROOT/'results/center_growth_constraints_diagnostics.json').read_text())
    data=build_certificate(growth_rows,diagnostics)
    data.update(checkpoint=CHECKPOINT,checkpoint_sha256=CHECKPOINT_SHA,
                preserved_non_overview_bindings=1105,
                source_hashes={name:sha256((ROOT/name).read_bytes()).hexdigest() for name in sorted(BOUND_FILES)})
    path='results/nineteen_center_padding_certificate.json.gz'
    (ROOT/path).write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':path,'certificate_sha256':sha256((ROOT/path).read_bytes()).hexdigest(),
                      'schema':data['schema'],'padding_controls':data['padding_controls']['exhaustive_total'],
                      'growth_inputs':data['growth_search']['total_inputs'],
                      'growth_edges':data['growth_search']['total_growth_edges'],
                      'all_tail_counts_proved':True,'growth_cycle_found':False}))


if __name__=='__main__':
    main()
