"""Independent sparse-polynomial and scalar review of fixed core contexts.

Run from any working directory; writes the compact English review artifact.
The constructor, generator, and their polynomial engine are not imported.
"""

from pathlib import Path
from collections import defaultdict,Counter
import hashlib,json,re
ROOT=Path(__file__).resolve().parents[1]
class P:
 n=7
 def __init__(self,value=0):
  self.d=dict(value) if isinstance(value,dict) else ({(0,)*self.n:value} if value else {})
 def __add__(self,other):
  other=other if isinstance(other,P) else P(other); out=defaultdict(int,self.d)
  for mon,c in other.d.items():out[mon]+=c
  return P({mon:c for mon,c in out.items() if c})
 __radd__=__add__
 def __neg__(self):return P({m:-c for m,c in self.d.items()})
 def __sub__(self,other):return self+-P(other) if not isinstance(other,P) else self+-other
 def __rsub__(self,other):return -self+other
 def __mul__(self,other):
  other=other if isinstance(other,P) else P(other); out=defaultdict(int)
  for m,c in self.d.items():
   for n,d in other.d.items():out[tuple(a+b for a,b in zip(m,n))]+=c*d
  return P({mon:c for mon,c in out.items() if c})
 __rmul__=__mul__
 def __pow__(self,n):
  out=P(1)
  for _ in range(n):out=out*self
  return out
 def __bool__(self):return bool(self.d)

def var(i):return P({tuple(int(j==i) for j in range(P.n)):1})
b,B,s,w,wr,zr,fr=map(var,range(7))
z=w+b*wr+b-1-B; f=z+zr+1; y=f+b*fr+b-1-b*B
yr=(b-1)*b*B+b*w-y-1
W=(w,wr,B);Z=(z,zr,b*B);F=(f,fr,b*B);Y=(y,yr,b*b*B)
M=(b-1,b-1,b);O=(P(0),P(0),b)
def comp(word):a,ar,p=word;return p-1-a,p-1-ar,p
def cat(*words):
 a=ar=P(0);p=P(1)
 for c,cr,q in words:a,ar,p=a*q+c,cr*p+ar,p*q
 return a,ar,p
zero_r=(P(0),P(0),s);max_r=(s-1,s-1,s)
zero_r1=(P(0),P(0),b*s);max_r1=(b*s-1,b*s-1,b*s)
L=cat(W,zero_r1,comp(F));R=cat(comp(F),max_r1,W)
pairs=[(cat(L,M),cat(O,R)),
 (cat(Z,max_r,comp(Y)),cat(comp(Y),zero_r,Z)),
 (cat(F,zero_r1,comp(W),M),cat(O,comp(W),max_r1,F)),
 (cat(Y,max_r,comp(Z)),cat(comp(Z),zero_r,Y)),
 (cat(M,L),cat(R,O))]
p=b*b*b*B*B*s
for i,(A,C) in enumerate(pairs):assert not A[2]-p and not C[2]-p,(i,'width')
for i,((a,ar,_),(c,cr,_)) in enumerate(pairs[:-1]):
 aa,cc=pairs[i+1][0][0],pairs[i+1][1][0]
 if i%2==0:res=(a+b*cr+1-p-b*aa,c+b*ar+b-1-(b-1)*p-cc)
 else:res=(a+cr-aa,c+ar+1-p-cc)
 assert not any(res),(i,'residual')
# Polynomial composition: separately treat six values and two base powers.
P.n=11
b,p,q,a,ar,c,cr,u,ur,v,vr=map(var,range(11))
A=a*q+u;AR=ur*p+ar;C=v*p+c;CR=cr*q+vr
# Multiply raw left identity by b, avoiding any division.
assert not ((A+b*CR+1-p*q)-((a+b*cr+1-p)*q+(u+b*vr+1-q)))
assert not ((C+b*AR+b-1-(b-1)*p*q)-((v+b*ur+b-1-(b-1)*q)*p+c+b*ar+b-1-(b-1)*p))
assert not ((A+CR)-((a+cr)*q+u+vr))
assert not ((C+AR+1-p*q)-((v+ur+1-q)*p+c+ar+1-p))

# Independently verify the two unrestricted half-step defect expansions.
b,p,q,a,ar,c,cr,x,xr,aa,cc=map(var,range(11))
value=a*q*p+p*x+c; reverse=cr*q*p+p*xr+ar
raw_inner=x+b*xr+b-1-q
raw_actual=value+b*reverse+b-1-p*p*q
raw_target=aa*b*q*p+p*raw_inner+cc
raw_defect=(a+b*cr+1-p-b*aa)*p*q+c+b*ar+b-1-(b-1)*p-cc
assert not raw_actual-raw_target-raw_defect
sum_target=aa*q*p+p*(x+xr+1)+cc
sum_defect=(a+cr-aa)*p*q+c+ar+1-p-cc
assert not value+reverse+1-sum_target-sum_defect

def num(word,b):
 out=0
 for d in word:out=out*b+d
 return out

def scalar_pairs(record):
 b=record['base'];k=record['half_width'];p=b**k;M=b-1
 pairs=record['phase_pairs'];L=record['left'];R=record['right']
 assert pairs[0]==[L+[M],[0]+R]
 assert pairs[-1]==[[M]+L,R+[0]]
 for i,(A,C) in enumerate(pairs):
  assert len(A)==len(C)==k
  assert all(type(d)==int and 0<=d<b for d in A+C)
  if i==4:break
  a,ar,c,cr=num(A,b),num(A[::-1],b),num(C,b),num(C[::-1],b)
  aa,cc=map(lambda x:num(x,b),pairs[i+1])
  if i%2==0:assert b*aa==a+b*cr+1-p and cc==c+b*ar+M-M*p
  else:assert aa==a+cr and cc==c+ar+1-p
  assert 0<=aa<p and 0<=cc<p

payload=json.loads((ROOT/'results/core_contexts.json').read_text())
for name,digest in payload['sources_sha256'].items():assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
for row in payload['contexts']:scalar_pairs(row)
for row in payload['compositions']:
 r=dict(row,base=146,half_width=len(row['left'])+1);scalar_pairs(r)
expected_pairs=[
 [[36,82,112,49,55,72,145],[0,72,55,50,111,81,37]],
 [[36,118,48,16,104,127,73],[72,127,105,17,47,118,36]],
 [[73,90,95,34,64,108,145],[0,109,63,33,96,90,73]],
 [[73,18,40,128,98,27,109],[109,27,97,129,41,18,72]],
 [[145,36,82,112,49,55,72],[72,55,50,111,81,37,0]]]
special=payload['contexts'][payload['base146_additional_context_index']]
assert special['phase_pairs']==expected_pairs
W=[36,10,92,9,37];Z=[36,45,102,102,46,36];F=[72,92,59,58,91,73];Y=[73,18,4,119,5,18,72]
for i,(word,target) in enumerate(zip([W,Z,F,Y],[Z,F,Y,[145]+W+[0]])):
 actual=num(word,146)+(146 if i%2==0 else 1)*num(word[::-1],146)+(145-146**len(word) if i%2==0 else 1)
 assert actual==num(target,146)
# Recompute the rejected binary wrapper-II update without calling the constructor.
A=[0,1,0,0,1,0,1];C=[0,1,0,1,1,0,1];b=2;p=128;history=[]
for phase in range(3):
 a,ar,c,cr=num(A,b),num(A[::-1],b),num(C,b),num(C[::-1],b)
 numerator=a+b*cr+1-p if phase%2==0 else None
 history.append({'phase':phase,'a':a,'c':c,'raw_left_numerator':numerator})
 if phase==2:assert numerator==135 and numerator%2==1;break
 aa=(numerator//b if phase%2==0 else a+cr)
 cc=(c+b*ar+1-p if phase%2==0 else c+ar+1-p)
 A=[int(d) for d in f'{aa:07b}'];C=[int(d) for d in f'{cc:07b}']
counts=dict(Counter(row['kind'] for row in payload['contexts']))
assert counts=={'padding':13,'wrapper_I':213,'wrapper_II':150,'base146_additional_branch':1}
assert len(payload['rejected_wrapper_II_contexts'])==63
paths=['docs/fixed-core-contexts.md','lychrelf/core_contexts.py','scripts/certify_core_contexts.py','results/core_contexts.json','docs/universal-core-wrappers.md','results/run_core_lifts.json']
report={
 'status':'passed_after_documentation_clarifications',
 'scope':'Independent conceptual review and exact sparse polynomial/scalar checks. Root owns the separate application-column validator and implementation tests.',
 'source_and_proof_sha256':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in paths},
 'formal_checks':{
  'engine':'A separate sparse integer polynomial implementation; no symbolic package or production constructor imported.',
  'wrapper_I_free_variables':['b','B=b^ell','s=b^r','w','reverse_w','reverse_z','reverse_f'],
  'source_elimination':'z=w+b*reverse_w+b-1-B; f=z+reverse_z+1; y=f+b*reverse_f+b-1-b*B; reverse_y=(b-1)*b*B+b*w-y-1.',
  'wrapper_I_transition_residuals':8,'wrapper_I_context_width_identities':10,
  'unrestricted_half_step_defect_identities':2,'semigroup_transition_identities':4,'raw_left_composition_division':'Identity checked after multiplication by b; the two source integral quotients give the integral composed quotient.'},
 'scalar_checks':{'complete_context_pairs':377,'complete_composition_pairs':35,'context_kind_counts':counts,'base146_displayed_pairs':5,'base146_displayed_core_transitions':4},
 'wrapper_II_counterexample':{'valid_source':[[0,1],[0,1,0],[1,0,1],[1,0,0,0]],'extension':0,'half_width':7,'scalar_history':history,'failure':'Second raw left numerator is 135, so integrality fails.'},
 'mathematical_findings':[
  'The defect expansions and four-transition closure have the stated signs and powers.',
  'Legal concatenation targets imply every source-dependent intermediate is nonnegative and fits its required fixed width; leading zeros cause no exception.',
  'The certificate requires n>=1,k>=1,b>=2. Empty L,R are allowed and represent padding, not identity.',
  'Composition orders are left A_i A_i_prime and right B_i_prime B_i. Their widths add, all four update identities hold, and associativity follows from word concatenation.',
  'Wrapper I has a formal all-source proof: all eight context equations vanish after exact substitution of the source equations; every displayed context has width 2ell+r+3.',
  'Wrapper II is correctly treated as a finite tested subpopulation, with its failed universal claim explicitly rejected.'],
 'documentation_corrections':[
  {'section':'4','change':'Removed the undefined expression aa_p+c_p and stated the two segment values directly.'},
  {'section':'4','change':'Qualified padding=Phi^2 as an identity on returning cores, rather than arbitrary raw words.'}],
 'remaining_issues':[],
 'review_check_source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
report['related_conceptual_reviews']={'base146_constructor_obstruction': {'proof_document': 'docs/core-constructor-obstructions.md', 'sections_reviewed': '5, 6, and 7', 'status': 'passed_no_correction', 'findings': ['The endpoint map 37->73->0 and padding commutation give the stated unique Phi-root form; stripping is unambiguous because primitive and once-shifted endpoint classes do not begin with 145.', 'For an outer source Phi^(2q)(V), stripping q pairs leaves V 0^q H M^q V. For Phi^(2q+1)(V), using phase 2 then stripping one further pair leaves V 0^(q+1) H_prime M^(q+1) V.', 'All cited nonempty run constructions and both wrapper types have the two disjoint source copies in phases 0 and 2. Their positive separating width makes the surviving border proper.', 'In U_r the pair (36,82) occurs only initially, and the final digit 37 differs from the first digit 36. Thus every U_r is unbordered, primitive, and distinguished by width.', 'The no-finite-seed conclusion follows for exactly the listed operations; it does not rule out the new asymmetric context operation or the finite auxiliary grammar.'], 'scope': 'Conceptual review of the normal-form and obstruction proof, assuming the separately validated complete literal grammar; no repeat of that graph audit.'}, 'raw_plateau_acceptance': {'proof_document': 'docs/raw-plateau-acceptance.md', 'sections_reviewed': '3 and 4, with center conventions checked against Section 5', 'status': 'passed_no_correction', 'findings': ['Every delayed predecessor digit must either be its single center or participate in a first opposite pair. Empty and one-digit output centers select these same two cases respectively.', 'Recursive child replacement preserves the entire remaining word language by induction in predecessor depth, including empty-center acceptance.', 'A branch is discarded only when neither necessary predecessor continuation can survive. Non-DEAD is used as a conservative possibility, never as a claim of coaccessibility.', 'The separate DEAD=False marker is never confused by identity checks with the valid initial None sentinel; the public step translates proven emptiness back to its existing None rejection contract.'], 'tests_owned': 'tests/test_raw_plateau_acceptance.py', 'test_result': {'tests': 5, 'status': 'passed', 'complete_scalar_targets': 29079, 'accepted_center_parities': [0, 1], 'state_and_time_cap_controls': True, 'primary_graph': [52, 50, 9, 10]}, 'scope': 'Targeted tests and conceptual pruning proof. No changes to frozen production sources or previous certificates.'}}
for name in ('docs/core-constructor-obstructions.md', 'docs/raw-plateau-acceptance.md',
             'lychrelf/raw_plateau_acceptance.py', 'tests/test_raw_plateau_acceptance.py'):
 report['source_and_proof_sha256'][name]=hashlib.sha256((ROOT/name).read_bytes()).hexdigest()
# Keep the acceptance-test result reproducible rather than copying an earlier status.
import io, sys, unittest
sys.path.insert(0,str(ROOT))
suite=unittest.defaultTestLoader.loadTestsFromName('tests.test_raw_plateau_acceptance')
output=io.StringIO()
result=unittest.TextTestRunner(stream=output,verbosity=2).run(suite)
assert result.wasSuccessful(),output.getvalue()
report['related_conceptual_reviews']['raw_plateau_acceptance']['test_result']['tests']=result.testsRun
report['review_check_source']='scripts/review_core_contexts.py'
(ROOT/'results/core_context_review.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'formal_residuals':24,'contexts':377,'compositions':35,'wrapper_II_failing_numerator':135}))
