"""Independently reconstruct the saved budgeted pulse bridge certificate."""

from pathlib import Path
from hashlib import sha256
from itertools import product
from fractions import Fraction as Q
import json
root=Path(__file__).resolve().parents[1]
d=json.loads((root/'results/odd_pulse_budgeted_finite_bridge.json').read_text())
for path,digest in d['source_sha256'].items():
 assert sha256((root/path).read_bytes()).hexdigest()==digest,path

def inv(base,row,y):
 a,d,e,f,p=row; ans=set()
 if not 0<=p<base or not 0<=y-p<base:return ans
 for E in (0,1):
  s=y-p-e+base*E
  for A,D in product((0,1),repeat=2):
   diff=a-D+base*(d-A)
   if (s+diff)%2:continue
   u=(s+diff)//2;v=s-u;x=u-a+base*A
   if not (0<=u<base and 0<=v<base and 0<=x<=2*base-2):continue
   for F in (0,1):
    pending=s+F-base*f
    if 0<=pending<base:ans.add((x,(A,D,E,F,pending)))
 return ans

def ref(N,w):
 m=(N-9)//4
 solutions=[]
 for c,d in product((0,1),repeat=2):
  # Reconstruct r using the exact coordinate identity and its class interval.
  r=(w-(c+2*d+3)*pow(2,-1,N))%N
  lo,hi={(1,0):(-1,m-1),(1,1):(m,2*m),(0,0):(0,m),(0,1):(m+1,2*m+1)}[c,d]
  if lo<=r<=hi:solutions.append((c,d,r))
 assert len(solutions)==1
 return solutions[0]

edges=comparisons=0
summary=[]
for case in d['finite_cases']:
 N=case['N'];base=case['base'];m=(N-9)//4
 frontier={(1,0,e,f,(m-1)//2-e+f) for e,f in product((0,1),repeat=2)}
 phase=2;edge_count=0;comp=0
 for layer in case['layers']:
  assert phase==layer['phase']
  states=list(map(tuple,layer['states'])); targets=list(map(tuple,layer['target_states']))
  assert states==sorted(frontier) and states
  w=-3*pow(-2,phase-2,N)%N
  assert w==layer['coordinate']
  c,d0,r=ref(N,w);next_c,D,next_r=ref(N,-2*w%N)
  assert (c,d0,r)==tuple(layer['reference']) and next_c==d0
  C=3*m+1-m*d0-r-c-D if phase%2==0 else m-1-r+(3*m+2)*d0
  assert layer['outputs']==[C,C+m]
  expected=set();next_frontier=set()
  for i,row in enumerate(states):
   assert row[4]+row[2]-row[3] not in (-1,0,2*m,base)
   for beta,y in enumerate((C,C+m)):
    local=inv(base,row,y);comp+=1
    for x,target in local:
     next_frontier.add(target);expected.add((i,beta,x,target))
  encoded={(i,beta,x,targets[k]) for i,beta,x,k in layer['edges']}
  assert encoded==expected and len(encoded)==len(layer['edges'])
  assert targets==sorted(next_frontier)
  frontier=next_frontier;phase+=1;edge_count+=len(encoded)
 assert not frontier and phase==case['first_empty_phase']<=case['J_minus_1']
 assert edge_count==case['raw_edges'] and comp==case['source_output_comparisons']
 edges+=edge_count;comparisons+=comp
 summary.append([N,phase,edge_count,comp])
assert edges==2440 and comparisons==2472
for row in d['budget_controls']:
 N=row['N'];S=min(Q(N-328,32),Q(N-105,36))
 assert Q(row['maximal_budget'])==S
 margins=[N-32*S-328,N-16*S-252,N-36*S-105,3*N-16*S-143]
 assert list(map(Q,row['four_margins']))==margins and min(margins)>=0
result=dict(status='independent_saved_frontier_and_budget_audit_passed',
            sources=len(d['source_sha256']),edges=edges,
            source_output_pairs=comparisons,cases=summary,
            imports_authored_raw_inverter=False,
            archived_historical_raw_suites_rerun=False)
paths=['docs/odd-pulse-budgeted-finite-bridge.md',
       'scripts/validate_odd_pulse_budgeted_finite_bridge.py',
       'results/odd_pulse_budgeted_finite_bridge.json',
       'docs/odd-pulse-residual-arithmetic-bridge-review.md',
       'scripts/odd-pulse-residual-arithmetic-bridge-review.py']
result['source_sha256']={p:sha256((root/p).read_bytes()).hexdigest() for p in paths}
(root/'results/odd-pulse-residual-arithmetic-bridge-review.json').write_text(
    json.dumps(result,indent=2,sort_keys=True)+'\n',encoding='utf-8')
print(json.dumps({k:v for k,v in result.items() if k!='source_sha256'}))
