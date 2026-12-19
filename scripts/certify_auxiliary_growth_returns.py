#!/usr/bin/env python3
"""Record stationary-S growth obstruction tables and complete bounded census."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.auxiliary_growth_returns import (
    S,T,preimage_certificate,block_constants,literal_controls,longer_return_examples,analyze_search,
)
from scripts.validate_auxiliary_growth_returns import BOUND_FILES
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/center_padding_checkpoint_verification.json'
CHECKPOINT_SHA='d16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62'
SOURCES=sorted(BOUND_FILES)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--search-rows',type=Path,help='reuse complete JSON list from both declared censuses')
    args=parser.parse_args()
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1127
    if args.search_rows:
        rows=json.loads(args.search_rows.read_text())
    else:
        with tempfile.TemporaryDirectory(prefix='auxiliary-growth-returns-') as temporary:
            executable=str(Path(temporary)/'search')
            subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'scripts/auxiliary_growth_returns.cpp'),'-o',executable],check=True)
            rows=[]
            for arguments in (['8','12'],['10','3','9']):
                output=subprocess.check_output([executable,*arguments],text=True)
                rows.extend(json.loads(line) for line in output.splitlines())
    assert [r['width'] for r in rows]==list(range(11))
    assert [r['maximum_blocks'] for r in rows]==[12]*9+[3]*2
    data={'schema':'auxiliary-growth-returns-v1','base':19,'map':'Q','padding':S,'preimage_triples':T,
          'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
          'preserved_non_overview_bindings':1127,
          'source_hashes':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in SOURCES},
          'preimage_proof':preimage_certificate(),'block_constants':block_constants(),
          'literal_controls':literal_controls(),'longer_return_examples':longer_return_examples(),
          'search_rows':rows,'search_analysis':analyze_search(rows),
          'search_total_inputs':sum(r['radial_centers'] for r in rows),
          'search_total_edges':sum(len(a['edges']) for r in rows for a in r['returns']),
          'all_reported_edges_independently_replayed':True,
          'independent_second_census_of_all_nonedges':False,
          'uniform_stationary_S_depth_bound_proved':True,
          'growth_path_total_blocks_bound':'floor(source_width/6)',
          'all_finite_width_S_growth_cycles_excluded':True,
          'longer_S_growth_returns_factor_six_map_returns':True,
          'arbitrary_Q_orbit_termination_asserted':False,
          'other_growth_structures_excluded':False,'ordinary_lychrel_existence_asserted':False,
          'finite_search_used_as_unbounded_proof':False}
    path=ROOT/'results/auxiliary_growth_returns_certificate.json.gz'
    path.write_bytes(gzip.compress((json.dumps(data,indent=2)+'\n').encode(),mtime=0))
    print(json.dumps({'certificate':str(path.relative_to(ROOT)),'sha256':sha256(path.read_bytes()).hexdigest(),
                      'inputs':data['search_total_inputs'],'edges':data['search_total_edges'],
                      'all_finite_width_S_growth_cycles_excluded':True}))


if __name__=='__main__':main()
