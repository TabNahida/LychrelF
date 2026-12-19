"""Certify exact residue-filtered finite searches without using solver UNSAT."""
import gzip,json
from pathlib import Path
import subprocess
import sys
import tempfile
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_base122_center_search import CHECKPOINT,CHECKPOINT_SHA,CERTIFICATE,FILES,digest,check_census
from scripts.validate_binary_guarded_returns import preserve


def build(rows=None):
    assert digest(ROOT/CHECKPOINT)==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==3122
    if rows is None:
        with tempfile.TemporaryDirectory(prefix='base122_center_producer_') as temporary:
            executable=Path(temporary)/'census'
            subprocess.run(['g++','-O3','-std=c++17',str(ROOT/'scripts/base122_center_search_census.cpp'),'-o',str(executable)],check=True)
            rows=[json.loads(subprocess.check_output([str(executable),str(width),str(1 if width<8 else 121),'1024','0'])) for width in range(10)]
    check_census(rows)
    frozen=json.loads(gzip.decompress((ROOT/'results/compatible_higher_periods_certificate.json.gz').read_bytes()))
    half_layers=[row['layers'][:5] for row in frozen['complete_center_boundary_layers']
                 if row['kind']=='tail' and row['phase']==0]
    return {'schema':'base122-center-search-v1','checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
            'preserved_non_overview_bindings':3122,'census':rows,'half_padding_layers':half_layers,
            'source_hashes':{name:digest(ROOT/name) for name in sorted(FILES)},
            'all_mixed_half_block_cycles_excluded_through_width':7,
            'nonmultiple_of_ten_half_block_cycles_excluded_through_width':9,
            'solver_unsat_used_as_proof':False,'infinite_seed_found':False}


def write(data):
    (ROOT/CERTIFICATE).write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
    print(json.dumps({'certificate':CERTIFICATE,'certificate_sha256':digest(ROOT/CERTIFICATE),
                      'census_sources':sum(r['sources'] for r in data['census'])}))


if __name__=='__main__':write(build())
