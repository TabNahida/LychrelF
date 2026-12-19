"""Reproduce exact queries; solver UNSAT remains an uncertified diagnostic."""
from hashlib import sha256
import gzip,json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from lychrelf.base122_center_search import query,solve
CASES=([(n,False,True,'bitvector') for n in (2,3,6,8,12,16)]+
       [(8,False,True,'integer')]+
       [(n,True,True,'bitvector') for n in (6,8,12,16,24,40)]+
       [(6,True,False,'bitvector'),(8,True,False,'bitvector'),(12,True,False,'bitvector'),
        (8,False,False,'bitvector'),(16,False,False,'bitvector')])


def main():
    records=[];queries=[]
    for width,half,fixed,arithmetic in CASES:
        problem=query(width,half_blocks=half,fixed=fixed,arithmetic=arithmetic,timeout_ms=10000)
        result=solve(problem);records.append(result);queries.append(problem['smt2'])
        print(json.dumps({k:result[k] for k in ('width','half_blocks','fixed_center','status','elapsed_seconds')}),flush=True)
    (ROOT/'results/base122_center_search_solver_probe.json').write_text(json.dumps({
        'schema':'base122-center-search-solver-v1','records':records,
        'unsat_independently_certified':False,'solver_unsat_used_as_proof':False},indent=2)+'\n')
    (ROOT/'results/base122_center_search_solver_queries.json.gz').write_bytes(
        gzip.compress(json.dumps(queries,separators=(',',':')).encode(),mtime=0))


if __name__=='__main__':main()
