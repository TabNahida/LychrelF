exec(open('/tmp/pulse_threshold_prime_scout.py').read().split('records=[]')[0])
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def factor_integer(N):
 z=subprocess.run(['factor',str(N)],capture_output=True,text=True,timeout=1,check=True)
 fs=tuple(map(int,z.stdout.split(':')[1].split()))
 assert math.prod(fs)==N
 return fs

@lru_cache(None)
def certified_prime(p):
 if p<2**64:return prime64(p)
 if not miller(p,(2,3,5,7,11,13,17,19,23,29,31,37)):return False
 fs=factor_integer(p-1)
 if not all(certified_prime(q) for q in fs):return False
 for q in set(fs):
  if not any(pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for a in range(2,30)):return False
 return True

def dlog_small_order(g,t,mod,d):
 if d>10**10:raise RuntimeError('compatibility order cap')
 width=math.isqrt(d)+1;table={};v=1
 for j in range(width):table.setdefault(v,j);v=v*g%mod
 multiplier=pow(pow(g,width,mod),-1,mod);v=t
 for i in range(width+1):
  if v in table:
   ans=i*width+table[v]
   if ans<d:return ans
  v=v*multiplier%mod
 raise AssertionError('known subgroup element was missing')

def member(target,components):
 for mod,o in components:
  if pow(target%mod,o,mod)!=1:return False,{'local_modulus':str(mod),'power':str(pow(target%mod,o,mod))}
 for i,(mod,o) in enumerate(components):
  for mod2,o2 in components[:i]:
   d=math.gcd(o,o2)
   if d==1:continue
   e=dlog_small_order(pow(-2,o//d,mod),pow(target%mod,o//d,mod),mod,d)
   e2=dlog_small_order(pow(-2,o2//d,mod2),pow(target%mod2,o2//d,mod2),mod2,d)
   if e!=e2:return False,{'incompatible_moduli':[str(mod),str(mod2)],'common_order':str(d),'exponent_residues':[e,e2]}
 return True,{'all_local_memberships_and_pairwise_CRT_compatibilities':True}

records=[];start=time.monotonic()
for n in range(21,81):
 N=3*4**n-16*n+21
 if math.gcd(N,15)!=1:continue
 begin=time.monotonic();rec={'n':n,'N':str(N),'bits':N.bit_length()}
 try:
  fs=factor_integer(N);rec['factors']=fs
  if not all(certified_prime(p) for p in fs):raise RuntimeError('factor primality unresolved')
  components=[]
  for p,k in Counter(fs).items():
   mod=p**k;o=(p-1)*p**(k-1)
   qs=set(factor_integer(p-1))|({p} if k>1 else set())
   if not all(certified_prime(q) for q in qs):raise RuntimeError('order factor primality unresolved')
   for q in qs:
    while o%q==0 and pow(-2,o//q,mod)==1:o//=q
   components.append((mod,o))
  rec['components']=[(str(a),str(o)) for a,o in components]
  vals={(o&-o).bit_length()-1 for _,o in components}
  rec['minus_one_in_H']=len(vals)==1 and min(vals)>0
  if rec['minus_one_in_H']:
   five,w=member(5,components);rec['five_in_H']=five;rec['five_evidence']=w
   if not five:
    ratio,w=member(3*pow(5,-1,N),components);rec['ratio_in_H']=ratio;rec['ratio_evidence']=w
    rec['qualifies']=ratio
  rec.setdefault('qualifies',False);rec['status']='certified_classified'
 except (subprocess.TimeoutExpired,RuntimeError) as ex:
  rec['status']='unresolved';rec['reason']=str(ex)
 rec['elapsed']=time.monotonic()-begin;records.append(rec)
 print(rec,flush=True)
 Path('/tmp/pulse_threshold_crt_scout.json').write_text(json.dumps({'records':records,'elapsed':time.monotonic()-start},indent=2)+'\n')
 if rec.get('qualifies'):break
