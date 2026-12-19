"""Record bounded solver diagnostics; unknown and unproved UNSAT imply no theorem."""
from hashlib import sha256
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.center_growth_constraints import problem,solve


def main():
    scopes=(('senary',[8,12,16,20,24,32,48,64,96],5000),
            ('nineteen',[0,1,2,4,6,8,10,12,16,20,24,32],8000))
    rows=[]
    for family,widths,timeout in scopes:
        for width in widths:
            row=solve(problem(family,width,timeout))
            rows.append(row)
            print(json.dumps(row),flush=True)
    sources=('lychrelf/center_growth_constraints.py','scripts/probe_center_growth_constraints.py',
             'lychrelf/temporal_plateau_buffers.py')
    result={'schema':'center-growth-constraints-diagnostics-v1','queries':rows,
            'solver_unsat_used_as_mathematical_proof':False,
            'unknown_used_as_exclusion':False,
            'source_hashes':{name:sha256((ROOT/name).read_bytes()).hexdigest() for name in sources}}
    (ROOT/'results/center_growth_constraints_diagnostics.json').write_text(json.dumps(result,indent=2)+'\n')


if __name__=='__main__':
    main()
