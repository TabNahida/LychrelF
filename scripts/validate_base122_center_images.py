"""Reconstruct the exact image recognizer from literal inverse columns."""
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import product
import gzip
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.validate_binary_guarded_returns import preserve

CHECKPOINT = 'results/boundary_checkpoint_verification.json'
CHECKPOINT_SHA = '3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf'
CERTIFICATE = 'results/base122_center_images_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, 'lychrelf/base122_center_images.py',
 'docs/base122-center-images.md', 'docs/compatible-higher-periods.md',
 'docs/base122-center-return-residues.md',
 'scripts/certify_base122_center_images.py', 'scripts/validate_base122_center_images.py',
 'tests/test_base122_center_images.py', 'scripts/validate_binary_guarded_returns.py',
 'scripts/validate_binary_flexible_returns.py'}
P = (199,109,129,116)
PB = tuple(242-x for x in P)
I = frozenset((a,b,c,d,9+a-b) for a,b,c,d in product((0,1),repeat=4))
J = frozenset((a,b,c,d,112+a-b) for a,b,c,d in product((0,1),repeat=4))


@lru_cache(None)
def inverse_column(q, high):
    alpha,beta,a,c,pending = q
    A,B = divmod(high-pending+alpha+122*beta,122)
    if A not in (0,1) or B not in (0,1):
        return ()
    total = pending-alpha+122*A
    result = []
    for D,E in product((0,1),repeat=2):
        difference = E+122*D-a-122*c
        low_h, high_h = (total-difference)//2, (total+difference)//2
        if (total-difference)%2 or not (0<=low_h<122 and 0<=high_h<122):
            continue
        original_sum = low_h-a+122*D
        if 0<=original_sum<=242:
            result.append(((A,B,D,E),original_sum))
    return tuple(result)


@lru_cache(None)
def rows(q):
    result = [set() for _ in range(243)]
    if q is None:
        for f in (0,1):
            for pending in range(122):
                result[242-9-f-pending].add((0,f,1,1,pending))
    else:
        for high in range(122):
            for carries,_ in inverse_column(q,high):
                for low in range(122):
                    result[242-high-low].add(carries+(low,))
    return tuple(frozenset(s) for s in result)


@lru_cache(None)
def closes(q,middle):
    if q is None:
        return middle==112
    if middle is not None:
        return any(A==B and D==E for (A,B,D,E),_ in inverse_column(q,121-middle))
    alpha,beta,a,c,pending = q
    for digit in range(122):
        h=2*digit+a-122*c
        if 0<=h<122 and 2*h+alpha-122*beta==pending:
            return True
    return False


def walk(states,pairs):
    for symbol in pairs:
        states=frozenset(z for q in states for z in rows(q)[symbol])
    return states


def decode(code,width):
    pairs=[]
    for _ in range(width//2):
        code,s=divmod(code,243);pairs.append(s)
    return tuple(pairs),code if width%2 else None


def digits(pairs,middle):
    return [min(s,121) for s in pairs]+([] if middle is None else [middle])+[
        max(s-121,0) for s in reversed(pairs)]


def radial(word):
    return tuple(word[i]+word[-1-i] for i in range(len(word)//2)), \
        word[len(word)//2] if len(word)%2 else None


def literal(word):
    h=[];carry=1
    for i in range(len(word)):
        carry,d=divmod(word[i]+word[-1-i]+carry,122);h.append(d)
    if carry!=1:
        return None
    output=[];carry=0
    for i in range(len(word)):
        carry,d=divmod(h[i]+h[-1-i]+carry,122);output.append(121-d)
    return output+[112-carry]


def witness_controls(data):
    count=0
    for row in data['controls']:
        n=row['width'];accepted=[]
        assert row['sources']==243**(n//2)*122**(n%2)
        for code in range(row['sources']):
            pairs,mid=decode(code,n)
            if any(closes(q,mid) for q in walk(I,pairs)):
                accepted.append(code)
        assert len(accepted)==row['accepted']
        assert accepted==[w['code'] for w in row['witnesses']]
        for witness in row['witnesses']:
            value,width=witness['preimage'];word=[]
            for _ in range(width):
                value,d=divmod(value,122);word.append(d)
            assert value==0 and width==n+7
            pairs,mid=decode(witness['code'],n)
            output=literal(word)
            assert output is not None
            assert radial(output)==(P+tuple(242-s for s in pairs),
                                    None if mid is None else 121-mid)
            count+=1
    return count


def exhaustive_image_controls(maximum_output_width=4):
    checked=0
    for width in range(maximum_output_width+1):
        images=set()
        if width:
            n=width-1
            for code in range(243**(n//2)*122**(n%2)):
                output=literal(digits(*decode(code,n)))
                if output is not None:
                    images.add(radial(output))
        for code in range(243**(width//2)*122**(width%2)):
            pair=decode(code,width)
            accepted=any(closes(q,pair[1]) for q in walk(frozenset((None,)),pair[0]))
            assert accepted==(pair in images),(width,code)
            checked+=1
    return checked


def rebuild_dfa():
    states=[I];index={I:0};transitions=[]
    for state in states:
        row=[]
        for symbol in range(243):
            target=frozenset(z for q in state for z in rows(q)[symbol])
            if target not in index:
                index[target]=len(states);states.append(target)
            row.append(index[target])
        transitions.append(row)
    even=[any(closes(q,None) for q in s) for s in states]
    odd=[sum(1<<m for m in range(122) if any(closes(q,m) for q in s)) for s in states]
    digest=sha256(struct.pack('<I',len(states)))
    for state,row,e,o in zip(states,transitions,even,odd):
        codes=sorted(16*q[4]+8*q[0]+4*q[1]+2*q[2]+q[3] for q in state)
        digest.update(struct.pack('<H',len(codes)))
        digest.update(struct.pack('<'+'H'*len(codes),*codes))
        digest.update(struct.pack('<'+'I'*243,*row))
        digest.update(bytes((int(e),))+o.to_bytes(16,'little'))
    counts={0:1};levels=[]
    for p in range(5):
        levels += [{'width':2*p,'accepted':sum(v*even[i] for i,v in counts.items())},
                   {'width':2*p+1,'accepted':sum(v*odd[i].bit_count() for i,v in counts.items())}]
        if p<4:
            nxt=Counter()
            for i,v in counts.items():
                for j in transitions[i]:nxt[j]+=v
            counts=nxt
    return {'states':len(states),'transitions':len(states)*243,
            'nfa_states':len(set().union(*states)), 'canonical_sha256_digest':digest.hexdigest(),
            'complete':True,'counts':levels}


def verify(data,check_bindings=True,full_dfa=True):
    if check_bindings:
        assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
        assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
        assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==3122
        assert data['preserved_non_overview_bindings']==3122
        assert set(data['source_hashes'])==BOUND_FILES
        for path,expected in data['source_hashes'].items():
            assert sha256((ROOT/path).read_bytes()).hexdigest()==expected,path
    assert data['base']==122 and data['half_block']==list(P) and data['full_block']==list(P+PB)
    assert data['residual_frontier']==[list(q) for q in sorted(I)]
    assert data['odd_half_frontier']==[list(q) for q in sorted(J)]
    specifications=((frozenset((None,)),P,J),(frozenset((None,)),P+PB,I),(I,P,J),(J,PB,I))
    assert len(data['frontier_paths'])==len(specifications)
    for saved,(initial,word,terminal) in zip(data['frontier_paths'],specifications):
        layers=[initial]
        for s in word:layers.append(walk(layers[-1],(s,)))
        expected={'start':sorted(initial,key=str),'word':word,
                  'layers':[sorted(layer,key=str) for layer in layers]}
        assert saved==json.loads(json.dumps(expected))
        assert layers[-1]==terminal
    assert frozenset(tuple(1-x for x in q[:4])+(121-q[4],) for q in J)==I
    witnesses=witness_controls(data)
    assert [r['width'] for r in data['controls']]==list(range(4))
    assert data['one_half_block_source_width_overhead']==7
    for key in ('all_positive_half_blocks_have_same_exact_residual_image_language',
                'every_accepted_center_has_preimage_for_one_half_block',
                'cycle_vertices_must_belong_to_residual_language'):
        assert data[key] is True
    for key in ('every_accepted_center_persists_asserted','ordinary_lychrel_existence_asserted'):
        assert data[key] is False
    if full_dfa:
        assert data['dfa']==rebuild_dfa()
    assert data['twisted_return_multiplier_mod121']==(-pow(4,8,121))%121==46
    assert data['twisted_return_multiplier_order_mod121']==next(
        k for k in range(1,111) if pow(46,k,121)==1)==110
    assert data['odd_width_return_target_mod123']==112
    assert (sum((-1)**i*s for i,s in enumerate(P))-2-112)%123==112
    for k in range(1,221):
        for c in range(121):
            fixed=(pow(46,k,121)-1)*(c-95)%121==0
            required=c==95 if k%10 else (c%11==7 if k%110 else True)
            assert fixed==required
    return {'complete_dfa_reconstructed':full_dfa,'finite_center_witnesses_replayed':witnesses,
            'complete_residual_controls':sum(r['sources'] for r in data['controls']),
            'complete_literal_image_targets':exhaustive_image_controls(),
            'twisted_modular_control_cases':26620,
            'ordinary_lychrel_existence_asserted':False}


if __name__=='__main__':
    raw=(ROOT/CERTIFICATE).read_bytes();data=json.loads(gzip.decompress(raw))
    report={'status':'base122_center_images_independently_verified',
            'certificate':CERTIFICATE,'certificate_sha256':sha256(raw).hexdigest(),
            'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
            'preserved_non_overview_bindings':3122,**verify(data)}
    (ROOT/'results/base122_center_images_validation.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
