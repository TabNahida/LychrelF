"""Capped forward-image diagnostic; no claim of infinite survival."""
import json
from pathlib import Path
import sys
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from collections import defaultdict
from lychrelf.plateau_backward_languages import determinize, CAP, bad

def forward(dfa,b,op,alpha):
 old,accept,start=dfa;grows=op=='F'
 rows=[defaultdict(set),defaultdict(set)];rows[1][2*b-1].add(0)
 labels=[];index={}
 def add(key):
  if key not in index:
   index[key]=len(rows);labels.append(key);rows.append(defaultdict(set))
   if len(rows)>CAP:raise RuntimeError(('product cap',len(rows),0))
  return index[key]
 starts={add((start,alpha,h,h if grows else 0)) for h in ((0,1) if grows else (0,))}
 for q,c,d,k in labels:
  row=rows[index[q,c,d,k]]
  for s in range(2*b-1):
   following=old[q][s]
   if following<0:continue
   nc,lo=divmod(s+c,b)
   for nd in (0,1):
    hi=s+nd-b*d
    if 0<=hi<b:
     row[lo+(k if grows else hi)].add(add((following,nc,nd,hi if grows else 0)))
  for n,x,sym in [(0,0,2*b-1)]+[(1,x,2*b+x) for x in range(b)]:
   if old[q][sym] not in accept:continue
   total=2*x+c
   if total//(b**n)!=d:continue
   v=total%(b**n)+(k*b**n if grows else 0);width=n+grows
   if width==0:row[2*b-1].add(0)
   elif width==1:row[2*b+v].add(0)
   else:row[v%b+v//b].add(1)
 out,subs=determinize(rows,{0},starts,3*b)
 return out,(len(rows),subs,len(out[0]))

def intersection(a,b):
 ar,aa,a0=a;br,ba,b0=b
 todo=[(a0,b0)];seen=set(todo);accept=0
 for x,y in todo:
  accept+=x in aa and y in ba
  for a1,b1 in zip(ar[x],br[y]):
   if a1>=0 and b1>=0 and (a1,b1) not in seen:
    seen.add((a1,b1));todo.append((a1,b1))
 return len(todo),accept

if __name__ == '__main__':
 records = []
 for b in (3,4,5,6,10,14):
  dfa=([(0,)*(2*b-1)+(1,)*(b+1),(-1,)*(3*b)],{1},0)
  stages=[]
  for depth in range(1,7):
   try:
    dfa,c1=forward(dfa,b,'Z',1);dfa,c2=forward(dfa,b,'F',0)
   except RuntimeError as e:
    records.append({'base':b, 'completed_stages':stages,
                    'first_incomplete_depth':depth, 'reason':e.args[0]})
    break
   stages.append({'depth':depth, 'Z_sizes':c1, 'F_sizes':c2,
                  'intersection_with_exit_language':intersection(dfa,bad(b))})
  else:
   records.append({'base':b, 'completed_stages':stages, 'first_incomplete_depth':None})
  print(json.dumps(records[-1]), flush=True)
 from hashlib import sha256
 report={'schema':'plateau-forward-image-probe-v1', 'state_cap':CAP,
         'infinite_survival_asserted':False, 'ordinary_existence_asserted':False,
         'source_hashes':{name:sha256((ROOT/name).read_bytes()).hexdigest() for name in
                          ('scripts/probe_plateau_forward_images.py', 'lychrelf/plateau_backward_languages.py')},
         'batches':records}
 (ROOT/'results/plateau_forward_image_probe.json').write_text(json.dumps(report, indent=2)+'\n')
