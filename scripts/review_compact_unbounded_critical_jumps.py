#!/usr/bin/env python3
"""Independent finite prefix checks for nu=24r+9; no root-cycle enumeration."""
import hashlib,json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / "results/compact_unbounded_critical_jumps_review.json"
SOURCES = (
    "scripts/review_compact_unbounded_critical_jumps.py",
    "docs/compact-unbounded-critical-jumps.md",
    "scripts/verify_compact_unbounded_critical_jumps.py",
    "results/compact_unbounded_critical_jumps.json",
    "docs/odd-interval-centers.md",
)
NUS=(9,33,57,105)
def rev(v,n,b):
 out=0
 for _ in range(n):v,x=divmod(v,b);out=out*b+x
 assert v==0
 return out
def digits(v,n,b):
 out=[]
 for _ in range(n):v,x=divmod(v,b);out.append(x)
 assert v==0
 return out
def q(v,n,b):
 first=v+rev(v,n,b)
 assert first<b**n
 return first+rev(first,n,b)+1,n+1
def state(kind,k):
 bits={'A':(0,0,1,1),'B':(0,1,1,0),'C':(1,0,0,1),'D':(1,1,0,0)}
 return bits[kind]+(k,)
def edge(b,q,z,x,y):
 a,d,e,f,k=q;A,D,E,F,K=z
 u=x+a-b*A;v=x+D-b*d;lo=u+v+e-b*E;hi=u+v+F-b*f
 assert 0<=x<=2*b-2 and all(0<=v<b for v in(u,v,lo,hi))
 assert lo+k==y and hi==K
 return u+v

def review(nu):
 assert nu>=9 and(nu-9)%24==0
 b=5*2**nu-5;m=b//2;p=nu+2;N=2*b+7
 assert N%7==N%17==0
 signed17={s*pow(2,i,17)%17 for i in range(8)for s in(-1,1)}
 assert 5 not in signed17 and signed17=={1,2,4,8,9,13,15,16}
 refs=[state('A',1)]
 for i in range(1,nu):refs.append(state('B',b-5*2**(i-1))if i%2 else state('C',5*2**(i-1)-1))
 refs +=[state('A',m),state('A',0),state('B',b-3),state('C',5)]
 S=[];critical=[]
 for i in range(p+1):
  q0,z=refs[i],refs[i+1];s=b*(1+q0[1])-q0[4]-1-z[1]
  second=edge(b,q0,z,s,s);S.append(s)
  if second==b-1:critical.append(i)
 assert critical==[nu] and S[p]==b+2
 T=S[:p];C=T[:];C[0]-=m
 heights=[0]+[(-1)**i for i in range(1,p+1)]
 rhos=[q0[4]+q0[1]-q0[0]+m*h for q0,h in zip(refs,heights)]
 assert [x%2 for x in rhos[1:]]==[0]+[1]*(nu-2)+[0,1,0]
 W=[];path=[(0,0,1,1,1)]
 for i,R in enumerate(rhos[1:]):
  a,d,e,f,k=path[-1];D=(R-a)%2;x=(R-a-D)//2+b*d+m
  z=(d,D,1,1,R);edge(b,path[-1],z,x,C[i]);W.append(x);path.append(z)
 assert path[-1]==(1,1,1,1,m-1)
 assert W[0]==(3*m-3)//2 and C[0]==m-2 and S[0]==2*m-2
 low=[min(x,b-1)for x in W];high=[x-y for x,y in zip(W,low)]
 word=low+[2*m]+high[::-1]
 v=sum(x*b**i for i,x in enumerate(word));states=[(v,len(word))]
 for _ in range(2):states.append(q(*states[-1],b))
 words=[digits(v,n,b)for v,n in states]
 radial=[[w[i]+w[-1-i]for i in range(len(w)//2)]for w in words]
 exact=[next((i for i,x in enumerate(R)if x!=S[i]),len(R))for R in radial]
 assert radial[1][:p]==C and radial[2][:p]==T and exact==[0,0,p]
 centers=[w[p:-p]for w in words]
 assert centers==[[2*m],[2*m,m-1],[b-3,b-4,b-3]]
 assert radial[2][p]==2*b-6!=S[p]
 assert [n for _,n in states]==[2*nu+5,2*nu+6,2*nu+7]
 return dict(nu=nu,base=b,half_base=m,modulus=N,target_pair_count=p,
  reference_states=refs,reference_symbols=S,critical_indices_in_checked_prefix=critical,
  intermediate_prefix=C,source_pair_prefix=W,heights=heights,lifted_rhos=rhos,raw_source_path=path,
  states=[dict(retained_width=n,value_hex=hex(v),digits_low_first=w)for(v,n),w in zip(states,words)],
  radial_profiles=radial,exact_prefix_lengths=exact,centers=centers,
  literal_addition_columns=sum(2*n for _,n in states[:2]),
  full_root_cycle_enumerated=False)
def build_review():
 rows=[review(nu)for nu in NUS]
 return dict(schema='compact-critical-prefix-jump-independent-review-v1',controls=rows,
  literal_Q_maps=2*len(rows),literal_addition_columns=sum(r['literal_addition_columns']for r in rows),
  source_sha256={name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in SOURCES},
  family_positivity_argument='17 divides N and signed powers of2 modulo17 omit5',
  short_kernel_ancestry_asserted=False)
def main():
 report=build_review()
 REPORT.write_text(json.dumps(report,separators=(',',':'))+'\n')
 print(json.dumps(dict(status='passed',report=str(REPORT.relative_to(ROOT)),
  nu_controls=list(NUS),literal_Q_maps=report['literal_Q_maps'],
  literal_addition_columns=report['literal_addition_columns'])))

if __name__=='__main__':
 main()
