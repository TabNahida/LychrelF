"""Independent padding-domain checks and longer-center accepted-count checks.

The proof review is in docs/long-core-return-audit.md. The integer oracle
uses no generic graph-generator arithmetic. Center counts exercise radii
both two and three beyond their queue warm-up boundaries.
"""

import sys,itertools,json
from pathlib import Path
from collections import Counter
sys.path.insert(0, str(Path(__file__).resolve().parent))
from long_core_return_automaton import initial_states,transitions,finish_middle,even_center
from validate_long_core_returns import scalar_return

def rev(n,b,l):
 x=0
 for _ in range(l):n,d=divmod(n,b);x=x*b+d
 assert n==0
 return x

def F(n,b,l):
 z=n+b*rev(n,b,l)+b-1-b**l
 if not 0<=z<b**(l+1):return None
 f=z+1+rev(z,b,l+1)
 return f if 0<=f<b**(l+1) else None

def E(n,b,l,s):return (b**s-1)*b**(l+s)+b**s*n
commute=invalid=0
for b in range(2,9):
 for l in range(5):
  for n in range(b**l):
   f=F(n,b,l)
   for s in (1,2,3):
    pe=F(E(n,b,l,s),b,l+2*s)
    assert (pe is None)==(f is None)
    if f is None:invalid+=1
    else:assert pe==E(f,b,l+1,s)
    commute+=1
checks=words=sets=0
for b,r in ((2,2),(3,2),(4,2),(2,3),(3,3)):
 counts=Counter(initial_states(b,r));cache={}
 for depth in range(r+1):
  for s in counts:
   if s not in cache:cache[s]=list(transitions(b,r,s));sets+=1
  for even in (False,True):
   width=2*depth+1+int(even)
   if width<2*r-1:continue
   actual=(sum(n*sum(even_center(b,r,s,e) for e in cache[s]) for s,n in counts.items()) if even else sum(n for s,n in counts.items() if finish_middle(b,r,s)))
   expected=sum(scalar_return(b,r,list(ds)) for ds in itertools.product(range(b),repeat=width))
   assert actual==expected,(b,r,width,actual,expected)
   checks+=1;words+=b**width
  nxt=Counter()
  for s,n in counts.items():
   for e in cache[s]:nxt[e[0]]+=n
  counts=nxt
 print('case',b,r,'states',len(cache),flush=True)
report = {'status': 'independent_long_core_padding_and_center_audit_passed', 'proof_review': 'docs/long-core-return-audit.md', 'commutation_domain_checks': commute, 'undefined_domain_checks': invalid, 'accepted_count_comparisons': checks, 'direct_core_checks': words, 'distinct_transition_sets': sets, 'scope': 'Finite regression checks for the reviewed universal padding and center derivations; no all-period exclusion claimed.'}
output = Path(__file__).resolve().parents[1] / 'results/long_core_padding_independent_validation.json'
output.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
print(json.dumps(report))
