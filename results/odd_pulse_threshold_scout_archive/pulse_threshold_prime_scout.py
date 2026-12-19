import json,math,subprocess,time
from pathlib import Path

def miller(n,bases):
 if n<2:return False
 for p in (2,3,5,7,11,13,17,19,23,29,31,37):
  if n%p==0:return n==p
 d=n-1;s=0
 while d%2==0:s+=1;d//=2
 for a in bases:
  if a%n==0:continue
  x=pow(a,d,n)
  if x in (1,n-1):continue
  for _ in range(s-1):
   x=x*x%n
   if x==n-1:break
  else:return False
 return True

def prime64(n):
 return n<2**64 and miller(n,(2,325,9375,28178,450775,9780504,1795265022))
records=[];start=time.monotonic()
for n in range(21,121):
 N=3*4**n-16*n+21
 if not miller(N,(2,3,5,7,11,13,17,19,23,29,31,37)):continue
 rec={'n':n,'N':str(N),'bits':N.bit_length(),'probable_prime_only':True}
 try:
  f=subprocess.run(['factor',str(N-1)],capture_output=True,text=True,timeout=3,check=True)
  fs=list(map(int,f.stdout.split(':')[1].split()))
 except subprocess.TimeoutExpired:
  rec['status']='factor_timeout';records.append(rec);print(rec,flush=True);continue
 assert math.prod(fs)==N-1
 rec['factors_N_minus_one']=fs
 if not all(prime64(p) for p in fs):
  rec['status']='factor_primality_not_certified';records.append(rec);print(rec,flush=True);continue
 witnesses={}
 for q in set(fs):
  for a in range(2,100):
   if pow(a,N-1,N)==1 and math.gcd(pow(a,(N-1)//q,N)-1,N)==1:
    witnesses[q]=a;break
  else:break
 if len(witnesses)!=len(set(fs)):
  rec['status']='pocklington_failed';records.append(rec);print(rec,flush=True);continue
 rec['probable_prime_only']=False;rec['prime_certificate_witnesses']=witnesses
 order=N-1
 for q in set(fs):
  while order%q==0 and pow(-2,order//q,N)==1:order//=q
 rec['order']=str(order)
 rec['five_order_power']=str(pow(5,order,N))
 rec['ratio_order_power']=str(pow(3*pow(5,-1,N),order,N))
 rec['qualifies']=order%2==0 and rec['five_order_power']!='1' and rec['ratio_order_power']=='1'
 rec['status']='certified_prime_classified'
 records.append(rec);print(rec,flush=True)
 if rec['qualifies']:break
Path('/tmp/pulse_threshold_prime_scout.json').write_text(json.dumps({'records':records,'elapsed':time.monotonic()-start},indent=2)+'\n')
