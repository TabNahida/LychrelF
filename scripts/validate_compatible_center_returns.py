"""Independently rebuild both boundary paths and the complete finite census."""
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT='results/interface_checkpoint_verification.json'
CHECKPOINT_SHA='1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc'
CERTIFICATE='results/compatible_center_returns_certificate.json.gz'
HEADS=((7,6),(15,26))
PADDING=((16,40,31,31,35,16,26,34,26,19,6),(20,12,16,24,31,28,10,19,19,15,26))
BOUND_FILES={CHECKPOINT,'lychrelf/compatible_center_returns.py',
 'docs/compatible-center-returns.md','scripts/certify_compatible_center_returns.py',
 'scripts/validate_compatible_center_returns.py','tests/test_compatible_center_returns.py',
 'scripts/probe_compatible_center_returns.py','lychrelf/stationary_plateau_buffers.py',
 'docs/compatible-temporal-heads.md','docs/auxiliary-head-embeddings.md',
 'docs/base26-recurrent-centers.md','results/base26_recurrent_centers_certificate.json.gz',
 'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py'}


def columns(q,x):
    a,d,e,f,k=q
    for A,D,E,F in product((0,1),repeat=4):
        u,v=x+a-26*A,x+D-26*d
        low,high=u+v+e-26*E,u+v+F-26*f
        if all(0<=z<26 for z in (u,v,low,high)):
            yield low+k,(A,D,E,F,high)


def paths(phase,head=False):
    k=12 if phase==0 else 0
    roots=((0,0,1,0,0),(0,0,1,1,1)) if head else ((phase,0,0,0,k),(phase,0,0,1,k+1))
    words=HEADS if head else PADDING
    result=[(r,) for r in roots]
    for x,y in zip(words[phase],words[1-phase]):
        result=[path+(q,) for path in result for output,q in columns(path[-1],x) if output==y]
    return sorted(result)


def add_reverse(word,initial):
    result=[];carry=initial
    for i,x in enumerate(word):
        carry,digit=divmod(x+word[-1-i]+carry,26)
        result.append(digit)
    return result,carry


def literal(word,phase,narrow=False):
    first,carry=add_reverse(word,phase)
    if carry:return None
    second,carry=add_reverse(first,0)
    if narrow and not carry:return None
    return second+[(12 if phase==0 else 0)+carry]


def q_literal(word):
    first,carry=add_reverse(word,0)
    if carry:return None
    second,carry=add_reverse(first,1)
    return second+[carry]


def word_radial(word):
    return tuple(word[i]+word[-1-i] for i in range(len(word)//2)),word[len(word)//2] if len(word)%2 else None


def wrap(prefix,word,opposite=False):
    a=[min(s,25) for s in prefix];b=[max(s-25,0) for s in prefix]
    return (b if opposite else a)+word+list(reversed(a if opposite else b))


def digits(code,width):
    pairs=[]
    for _ in range(width//2):code,s=divmod(code,51);pairs.append(s)
    return wrap(pairs,[code] if width%2 else [])


def number(word):return sum(d*26**i for i,d in enumerate(word))


def control_record(phase,width,cap=256):
    counts={};survivors=0;returns=[];witness=None
    total=51**(width//2)*26**(width%2)
    for code in range(total):
        word=digits(code,width)
        for elapsed in range(cap):
            nxt=literal(word,(phase+elapsed)%2)
            if nxt is None:
                counts[elapsed]=counts.get(elapsed,0)+1
                break
            if witness is None and literal(word,(phase+elapsed)%2,True) is None:
                witness={'code':code,'elapsed':elapsed,'source':[number(word),len(word)],
                         'target':[number(nxt),len(nxt)]}
            word=nxt
            if (elapsed+1)%22==0:
                k=(elapsed+1)//22;p,m=word_radial(word)
                if p[:11*k]==PADDING[phase]*k:
                    returns.append({'code':code,'blocks':k,'target_radial':[list(p[11*k:]),m]})
        else:survivors+=1
    return {'phase':phase,'width':width,'sources':total,'cap':cap,
            'failure_histogram':sorted([n,c] for n,c in counts.items()),'cap_survivors':survivors,
            'return_edges':returns,'first_zero_branch_witness':witness}


def transport_controls():
    count=0;branches=set()
    for phase in (0,1):
        for width in range(5):
            for code in range(51**(width//2)*26**(width%2)):
                word=digits(code,width);nxt=literal(word,phase)
                if nxt is None:continue
                branches.add((phase,nxt[-1]-(12 if phase==0 else 0)))
                before,after=number(word),number(nxt)
                assert after%25==(4*before+(12 if phase==0 else 2))%25
                assert after%27==((4*before+2*phase-(12 if phase==0 else 0)) if width%2 else (12 if phase==0 else 0))%27
                for opposite in (False,True):
                    output=q_literal(wrap(HEADS[phase],word,opposite))
                    assert output is not None
                    target,middle=word_radial(nxt)
                    assert word_radial(output)==(HEADS[1-phase]+target,middle)
                    output=literal(wrap(PADDING[phase],word,opposite),phase)
                    assert output is not None
                    assert output==literal(wrap(PADDING[phase],word,opposite),phase,True)
                    assert word_radial(output)==(PADDING[1-phase]+target,middle)
                    count+=2
    assert branches=={(p,f) for p in (0,1) for f in (0,1)}
    return count


def verify(data,check_bindings=True):
    if check_bindings:
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
        assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==1389
        assert data['preserved_non_overview_bindings']==1389
        assert set(data['source_hashes'])==BOUND_FILES
        for path,digest in data['source_hashes'].items():assert sha256((ROOT/path).read_bytes()).hexdigest()==digest,path
    for phase in (0,1):
        k=12 if phase==0 else 0
        for head,key in ((True,'head_paths'),(False,'padding_paths')):
            rebuilt=paths(phase,head)
            assert len(rebuilt)==2
            assert {p[-1] for p in rebuilt}=={(phase,0,0,f,k+f) for f in (0,1)}
            assert json.loads(json.dumps(rebuilt))==data[key][phase]
        for blocks in range(5):
            for c in range(25):
                output=c
                for elapsed in range(22*blocks):output=(4*output+(12 if (phase+elapsed)%2==0 else 2))%25
                residue=(output-blocks*sum(PADDING[phase]))%25
                assert data['mod25_return_offsets'][phase][blocks][c]==residue
        for blocks in range(1,7):
            target=(0,12)[phase]
            prefix=sum((-1)**i*x for i,x in enumerate(PADDING[phase]*blocks))
            assert (prefix+(-1)**blocks*target)%27==target
    controls=[control_record(p,n) for p in (0,1) for n in range(5)]
    assert controls==data['finite_controls']
    assert data['prefix_sums']==[280,220] and data['alternating_prefix_sums']==[0,24]
    assert data['odd_width_return_target_mod27']==[0,12]
    for key in ('both_second_overflow_branches_retained','all_width_conditional_head_and_padding_laws',
                'one_block_embeds_broad_orbits_and_returns_into_narrow',
                'unrestricted_width_broad_narrow_infinite_existence_equivalent',
                'mixed_block_cycle_sufficient_for_infinite_auxiliary_orbit'):assert data[key] is True
    for key in ('all_width_finite_center_existence_asserted','ordinary_lychrel_existence_asserted',
                'solver_unsat_used_as_proof'):assert data[key] is False
    return {'complete_radial_sources':sum(r['sources'] for r in controls),
            'literal_transport_checks':transport_controls(),
            'complete_carry_paths':8,'all_four_phase_overflow_cases_checked':True,
            'bounded_return_edges':sum(len(r['return_edges']) for r in controls),
            'bounded_cap_survivors':sum(r['cap_survivors'] for r in controls)}


def main():
    payload=(ROOT/CERTIFICATE).read_bytes();data=json.loads(gzip.decompress(payload))
    report={'status':'compatible_center_returns_independently_verified',
            'certificate':CERTIFICATE,'certificate_sha256':sha256(payload).hexdigest(),
            'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
            'preserved_non_overview_bindings':1389,**verify(data)}
    (ROOT/'results/compatible_center_returns_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))


if __name__=='__main__':main()
