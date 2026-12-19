"""Reproduce two capped NFA composition attempts without asserting closure.

The E^3-filtered variant is sound only at completed waiting-state images,
using the separately proved W/E commutation. Both runs remain incomplete.
"""
from collections import defaultdict
import hashlib
import json
from pathlib import Path

CAP = 100000
ROOT = Path(__file__).resolve().parents[1]

def reduce(rows,accept,starts):
 rev=[set() for _ in rows]
 for i,row in enumerate(rows):
  for ts in row.values():
   for t in ts:rev[t].add(i)
 good=set(accept);queue=list(good)
 while queue:
  for s in rev[queue.pop()]:
   if s not in good:good.add(s);queue.append(s)
 mapping={s:i for i,s in enumerate(sorted(good))}
 rr=[{a:{mapping[t] for t in ts if t in mapping} for a,ts in rows[s].items() if any(t in mapping for t in ts)} for s in sorted(good)]
 aa={mapping[s] for s in accept};ss={mapping[s] for s in starts if s in mapping}
 group=[int(i in aa) for i in range(len(rr))]
 while True:
  eq={};ng=[]
  for i,row in enumerate(rr):
   sig=(i in aa,tuple((a,tuple(sorted({group[t] for t in ts}))) for a,ts in sorted(row.items())))
   ng.append(eq.setdefault(sig,len(eq)))
  if ng==group:break
  group=ng
 out=[{} for _ in eq]
 for i,row in enumerate(rr):out[group[i]]={a:{group[t] for t in ts} for a,ts in row.items()}
 return out,{group[s] for s in aa},{group[s] for s in ss},len(rr)

def transform(nfa,op,alpha,filter_e3=False):
 old,accept,initial=nfa
 grow=op in ('F','P','R');high=(0,1) if op=='F' else (int(op in ('L','R')),)
 rows=[defaultdict(set),defaultdict(set)];rows[1][4].add(0)
 keys=[];index={}
 def add(s):
  if s not in index:
   index[s]=len(rows);rows.append(defaultdict(set));keys.append(s)
   if len(rows)>CAP:raise RuntimeError(('nfa cap',len(rows)))
  return index[s]
 starts={add((q,alpha,h,h if op=='F' else int(op=='P'),0 if filter_e3 else 3)) for q in initial for h in high}
 for s in keys:
  q,c,d,k,e=s;i=index[s]
  for letter in range(4):
   a,z=letter&1,letter>>1
   nc,lo=divmod(a+z+c,2)
   for nd in (0,1):
    hi=a+z+nd-2*d
    if hi not in (0,1):continue
    sym=lo+2*(k if grow else hi)
    ne=(e+1 if sym==2 else 3) if e<3 else 3
    if e==2 and sym==2:continue
    for target in old[q].get(letter,()):rows[i][sym].add(add((target,nc,nd,hi if grow else 0,ne)))
  for n,x,sym in ((0,0,4),(1,0,5),(1,1,6)):
   if not accept.intersection(old[q].get(sym,())):continue
   total=2*x+c
   if total>>n!=d:continue
   value=total%(1<<n)+(k<<n if grow else 0);width=n+grow
   if width==0:rows[i][4].add(0)
   elif width==1:rows[i][5+value].add(0)
   elif not (e==2 and value==2):rows[i][value].add(1)
 out,acc,ss,trim=reduce(rows,{0},starts)
 return (out,acc,ss),{'product':len(rows),'trimmed':trim,'bisim':len(out),'edges':sum(len(ts) for r in out for ts in r.values())}


def run(filtered):
    nfa = ([{i: {0} for i in range(4)} | {i: {1} for i in range(4, 7)}, {}], {1}, {0})
    stages = []
    word = [('L', 1), ('F', 0), ('L', 1), ('P', 1)] + [('L', 0), ('P', 1)] * 4
    for phase, (operation, alpha) in enumerate(word):
        try:
            nfa, counts = transform(nfa, operation, alpha, filtered and operation == 'P')
        except RuntimeError as error:
            assert error.args[0] == ('nfa cap', 100001)
            return {'filtered_E3': filtered, 'complete': False, 'status': 'product_state_cap',
                    'cap': CAP, 'failed_phase': phase, 'discovered_product_states': 100001,
                    'completed_stages': stages}
        stages.append({'phase': phase, 'operation': operation, 'alpha': alpha, **counts})
    return {'filtered_E3': filtered, 'complete': True, 'completed_stages': stages}


def main():
    rows = [run(False), run(True)]
    assert all(not row['complete'] and row['failed_phase'] == 9 for row in rows)
    sources = ('scripts/explore_binary_nfa_composition.py', 'docs/binary-waiting-loops.md',
               'results/binary_waiting_loops_certificate.json')
    result = {'schema': 'binary-nfa-composition-probe-v1', 'runs': rows,
              'candidate_language_inclusion_asserted': False,
              'source_hashes': {name: hashlib.sha256((ROOT / name).read_bytes()).hexdigest() for name in sources}}
    (ROOT / 'results/binary_nfa_composition_probe.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(rows), flush=True)


if __name__ == '__main__':
    main()
