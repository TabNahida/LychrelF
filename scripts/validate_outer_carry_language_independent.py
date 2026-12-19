"""Independently validate the complete outer-carry graph and its languages.

Reconstruct every legal transition by solving all three column equations
for every state in the full target-state universe. No production automaton
functions are imported. Bounded arithmetic checks supplement, rather than
replace, the full reachable-graph and accepting-language verification.
"""

from collections import deque,Counter
from itertools import product
import json

import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--input', type=Path, default=Path('results/outer_carry_automata_bases2_36.json'))
parser.add_argument('--output', type=Path, default=Path('results/outer_carry_language_independent_validation.json'))
args = parser.parse_args()
saved=json.loads(args.input.read_text(encoding='utf-8'))
assert saved['minimum_base']==2 and saved['maximum_base']==36
assert [r['base'] for r in saved['rows']]==list(range(2,37))

def full_targets(b,state,first=False):
 A,E,d,F=state;R=S=0 if first else b-1
 found=[]
 # Independently solve the column equations over the entire target-state space.
 for A1,E1,d1,F1 in product(range(b),range(3),range(2),(-1,0,1)):
  B=R+b*E-2*A-E1
  Q=B+A+d-b*d1
  if 0<=B<b and 0<=Q<b and A+A1-Q+F1==S+b*F:
   found.append(((A1,E1,d1,F1),B,Q))
 return sorted(found)

def edges(edges):
 return sorted((tuple(e['target']),e['suffix_digit_least_first'],e['output_digit_least_first']) for e in edges)

def final(b,state):
 A,E,d,F=state
 # Direct final-column equations; no pre-simplified accepting predicate.
 B=E1=A1=F1=d1=0
 Q=A+d
 return 0<=Q<b and 2*A+B+E1==b-2+b*E and B+A+d==Q+b*d1 and A+A1-Q+F1==b*F

def rev(n,b,width):
 r=0
 for _ in range(width):n,x=divmod(n,b);r=r*b+x
 assert n==0
 return r

def digits_value(ds,b):
 n=0
 for d in ds:n=n*b+d
 return n

def outer(b,ds):
 a=len(ds);u=digits_value(ds,b);C=b**(a-1);D=b**a
 rem=D+C-2-2*u
 if rem%b:return None
 rv=rem//b
 if not 0<=rv<C:return None
 v=rev(rv,b,a-1);p=u+1+b*rv;t=v+rev(u,b,a)
 if not (C<=u<D and C<=p<D and 0<=v<C and 0<=t<D):return None
 if p+rev(t,b,a)+1!=b*(u+1):return None
 if rev(p,b,a)+rev(u,b,a)!=D:return None
 return u,v,p,t

transition_sets=0;accepted_bases=[];direct=0;count_checks=0
for row in saved['rows']:
 b=row['base'];initial=(1,1,0,0)
 init=full_targets(b,initial,True);transition_sets+=1
 assert edges(row['initial_edges'])==init
 universe={tuple(rec['state']):rec for rec in row['states']}
 assert len(universe)==len(row['states'])==row['reachable_state_count']<=18*b
 graph={}
 for state,rec in universe.items():
  graph[state]=full_targets(b,state);transition_sets+=1
  assert edges(rec['edges'])==graph[state]
  assert rec['accepting']==final(b,state)
  assert all(target in universe for target,_,_ in graph[state])
 reachable={target for target,_,_ in init};queue=deque(reachable)
 while queue:
  state=queue.popleft()
  for target,_,_ in graph[state]:
   if target not in reachable:reachable.add(target);queue.append(target)
 assert reachable==set(universe)
 accepts={s for s in universe if final(b,s)}
 assert accepts==set(map(tuple,row['accepting_states']))
 useful=set(accepts)
 while True:
  extra={s for s in universe if any(t in useful for t,_,_ in graph[s])}
  new=useful|extra
  if new==useful:break
  useful=new
 assert useful=={s for s,rec in universe.items() if rec['can_reach_acceptance']}
 assert len(useful)==row['coaccessible_state_count']
 counts=Counter(target for target,_,_ in init)
 for width in range(2,6):
  if b<=9:
   brute=0
   for u in range(b**(width-1),b**width):
    x=u;ds=[]
    for _ in range(width):x,d=divmod(x,b);ds.append(d)
    result=outer(b,ds[::-1])
    if result is not None:
     assert ds[-1]==1;brute+=1
   assert sum(n for s,n in counts.items() if s in accepts)==brute
   count_checks+=1
  nextcounts=Counter()
  for s,n in counts.items():
   for t,_,_ in graph[s]:nextcounts[t]+=n
  counts=nextcounts
 if not accepts:
  assert row['status']=='no_outer_shell_at_any_width'
  assert 'complete_language' not in row
  continue
 accepted_bases.append(b)
 lang=row['complete_language'];path=list(map(tuple,lang['coaccessible_path']))
 assert len(path)==len(set(path)) and set(path)==useful
 assert [t for t,_,_ in init if t in useful]==path[:1]
 for s,t in zip(path,path[1:]):assert [x for x,_,_ in graph[s] if x in useful]==[t]
 assert [x for x,_,_ in graph[path[-1]] if x in useful]==[path[-1]]
 assert accepts==set(path[-2:]) and path[-1][0]==b-1
 U=[1]+[s[0] for s in path[:-1]]
 assert U==lang['U_min_digits']==row['shortest_U_digits']
 assert len(U)==row['minimum_prefix_width']
 first=outer(b,U);assert first is not None
 for pad in (0,1,2,10,37,1000):
  result=outer(b,U+[b-1]*pad);assert result is not None
  u,v,p,t=result;u0,v0,p0,t0=first
  assert (v,p,t)==(v0,p0*b**pad,(b**pad-1)*b**len(U)+t0)
  direct+=1
assert accepted_bases == [2,14,20,24,26,36]
report = {
    "status": "independent_outer_language_validation_passed",
    "source": str(args.input),
    "minimum_base": 2,
    "maximum_base": 36,
    "transition_sets_reconstructed_over_every_target_state": transition_sets,
    "reachable_graphs_rebuilt": len(saved["rows"]),
    "all_recorded_edges_and_carry_boundaries_verified": True,
    "all_trimmed_language_witnesses_verified": True,
    "all_width_classification_justified_by_complete_finite_graph": True,
    "independent_bounded_count_checks": count_checks,
    "direct_equation_and_padding_checks": direct,
    "padding_lengths": [0,1,2,10,37,1000],
    "bases_with_outer_shells": accepted_bases,
    "minimal_prefix_widths": {str(r["base"]): r["minimum_prefix_width"] for r in saved["rows"] if r["accepting_states"]},
    "scope": "Only the stated outer-shell architecture; this is not a Lychrel-family existence proof.",
    "method": "No automaton generator imports: independently solve all target states, rebuild reachability, verify the complete useful graph, and replay the original outer equations.",
}
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(json.dumps(report, indent=2)+"\n", encoding="utf-8")
print(json.dumps(report))
