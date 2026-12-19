"""Save bounded solver diagnostics; never treat UNSAT as an independent proof."""
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.compatible_center_returns import query,solve
from scripts.validate_compatible_center_returns import CHECKPOINT,CHECKPOINT_SHA

CASES=((0,1,0,True,1000),(1,1,0,True,1000),(3,1,0,False,3000),
       (8,1,0,True,10000),(12,1,0,True,10000),(24,1,0,True,10000),
       (16,1,1,True,10000),(8,5,0,True,10000))


def main():
    records=[]
    for width,blocks,phase,fixed,timeout in CASES:
        record=solve(query(width,blocks,phase,timeout,fixed))
        records.append(record)
        print(json.dumps({k:record[k] for k in ('width','blocks','phase','status','elapsed_seconds')}),flush=True)
    data={'schema':'compatible-center-solver-diagnostics-v1','checkpoint':CHECKPOINT,
          'checkpoint_sha256':CHECKPOINT_SHA,
          'source_hashes':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in (
              'scripts/probe_compatible_center_returns.py','lychrelf/compatible_center_returns.py')},
          'records':records,'solver_unsat_independently_certified':False,
          'used_as_premise_of_unbounded_theorem':False}
    (ROOT/'results/compatible_center_returns_solver_probe.json').write_text(json.dumps(data,indent=2)+'\n')


if __name__=='__main__':main()
