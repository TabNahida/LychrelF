"""Retain bounded exact-L growth-return queries and replay every SAT model."""
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from lychrelf.base122_image_return_search import query, solve

CASES = []
for width, blocks in [(10,(1,)),(12,(1,)),(16,(1,)),(10,(1,1)),(12,(1,1)),
                      (16,(1,1)),(10,(1,2)),(12,(1,2)),(12,(1,)*10),(12,(1,)*110)]:
    CASES.append(('cycle', width, blocks, True, False))
for width, blocks in [(10,(1,)),(12,(1,)),(16,(1,)),(10,(1,1)),(12,(1,1)),
                      (16,(1,1)),(12,(1,2)),(16,(1,2)),(16,(2,)),(20,(1,))]:
    CASES.append(('open', width, blocks, False, False))
for width, blocks in [(10,(1,)),(12,(1,)),(16,(1,)),(20,(1,)),(24,(1,)),
                      (10,(2,)),(12,(2,)),(16,(2,))]:
    CASES.append(('nonprefix', width, blocks, False, True))
for width, blocks, cycle in [(24,(1,),True),(32,(1,),True),(48,(1,),True),
                            (64,(1,),True),(24,(1,1),True),(24,(1,2),True),
                            (12,(1,)*8+(2,),True),(12,(1,)*108+(2,),True),
                            (11,(1,),False),(13,(1,),False),(17,(1,),False),
                            (13,(1,),True),(17,(1,),True)]:
    CASES.append(('extended', width, blocks, cycle, False))


def problem_for(case):
    _, width, blocks, cycle, nonprefix = case
    return query(width, blocks, cycle, timeout_ms=10000,
                 forbid_initial_half_prefix=nonprefix)


def write(records, queries):
    result = {'schema': 'base122-image-return-probe-v1', 'records': records,
              'solver_unsat_used_as_proof': False, 'unsat_independently_certified': False}
    (ROOT/'results/base122_image_returns_solver_probe.json').write_text(json.dumps(result, indent=2)+'\n')
    (ROOT/'results/base122_image_returns_solver_queries.json.gz').write_bytes(
        gzip.compress(json.dumps(queries, separators=(',', ':')).encode(), mtime=0))


def main():
    records, queries = [], []
    for case in CASES:
        problem = problem_for(case)
        result = solve(problem)
        result['category'] = case[0]
        records.append(result); queries.append(problem['smt2'])
        print(json.dumps({key: result[key] for key in
              ('category','width','half_blocks','cycle','status','elapsed_seconds')}), flush=True)
    write(records, queries)


if __name__ == '__main__': main()
