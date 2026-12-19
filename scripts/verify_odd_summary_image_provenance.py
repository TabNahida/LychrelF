"""Exact one-predecessor summary relation: proof certificates and controls."""
from hashlib import sha256
from pathlib import Path
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.verify_odd_summary_successor_language import (
    J_EVEN,J_ODD,RELATION,radial_words,integer_q,integer_summary,integer_value,integer_digits)
NOTE='docs/odd-summary-image-provenance.md'
SCRIPT='scripts/verify_odd_summary_image_provenance.py'
REPORT='results/odd_summary_image_provenance.json'

RECIPES=[{'edge': [0, '000000', '000000'], 'predecessor_affine': [[0, 0]], 'lower': 1},
 {'edge': [0, '000000', '000011'],
  'predecessor_affine': [[2, -1], [16, 2], [3, 0], [2, 2], [0, 0]],
  'lower': 1},
 {'edge': [0, '000000', '011000'], 'predecessor_affine': [[4, -1], [14, 3], [0, 0]], 'lower': 1},
 {'edge': [0, '000000', '011011'], 'predecessor_affine': [[1, 0]], 'lower': 1},
 {'edge': [0, '000000', '100100'], 'predecessor_affine': [[4, -1], [11, 2], [0, 0]], 'lower': 1},
 {'edge': [0, '000000', '111100'], 'predecessor_affine': [[4, -1], [11, 3], [0, 0]], 'lower': 1},
 {'edge': [0, '000011', '000000'], 'predecessor_affine': [[4, 0], [0, 0], [0, 0]], 'lower': 1},
 {'edge': [0, '000011', '111100'],
  'predecessor_affine': [[4, -1], [16, 2], [16, 2], [4, 2], [0, 0]],
  'lower': 1},
 {'edge': [0, '001011', '000000'], 'predecessor_affine': [[2, 0]], 'lower': 1},
 {'edge': [0, '011000', '100100'],
  'predecessor_affine': [[8, 0], [16, 2], [8, 1], [0, 1], [0, 0]],
  'lower': 1},
 {'edge': [0, '011011', '000000'], 'predecessor_affine': [[6, 1]], 'lower': 1},
 {'edge': [0, '011011', '000011'],
  'predecessor_affine': [[6, -1], [16, 2], [16, 1], [4, 3], [0, 0]],
  'lower': 1},
 {'edge': [0, '011011', '011000'], 'predecessor_affine': [[8, 0], [2, 1], [0, 0]], 'lower': 1},
 {'edge': [0, '011011', '011011'], 'predecessor_affine': [[3, 0]], 'lower': 1},
 {'edge': [0, '011011', '100100'], 'predecessor_affine': [[8, 0], [0, 1], [0, 0]], 'lower': 1},
 {'edge': [0, '011011', '111100'], 'predecessor_affine': [[8, 0], [1, 1], [0, 0]], 'lower': 1},
 {'edge': [1, '000000', '000000'], 'predecessor_affine': [[0, 0], [0, 0]], 'lower': 1},
 {'edge': [1, '000000', '000011'],
  'predecessor_affine': [[2, -1], [16, 2], [6, 0], [0, 0], [2, 2], [0, 0]],
  'lower': 1},
 {'edge': [1, '000000', '011000'],
  'predecessor_affine': [[4, -1], [16, 2], [4, -1], [0, 0], [4, 3], [0, 0]],
  'lower': 1},
 {'edge': [1, '000000', '011011'], 'predecessor_affine': [[2, 0], [0, 0]], 'lower': 1},
 {'edge': [1, '000000', '100100'],
  'predecessor_affine': [[4, -1], [16, 2], [6, 1], [0, 0]],
  'lower': 1},
 {'edge': [1, '000000', '111100'],
  'predecessor_affine': [[4, -1], [16, 2], [4, 2], [0, 0]],
  'lower': 1},
 {'edge': [1, '000011', '000000'],
  'predecessor_affine': [[4, 0], [0, 0], [0, 0], [0, 0]],
  'lower': 1},
 {'edge': [1, '000011', '111100'],
  'predecessor_affine': [[4, -1], [16, 2], [16, 2], [8, 1], [4, 2], [0, 0]],
  'lower': 1},
 {'edge': [1, '011000', '100100'],
  'predecessor_affine': [[8, 0], [16, 2], [0, 1], [0, 0]],
  'lower': 1},
 {'edge': [1, '011011', '000000'], 'predecessor_affine': [[4, 0], [0, 0]], 'lower': 1},
 {'edge': [1, '011011', '000011'],
  'predecessor_affine': [[6, -1], [16, 2], [16, 2], [8, -1], [4, 3], [0, 0]],
  'lower': 2},
 {'edge': [1, '011011', '011000'],
  'predecessor_affine': [[8, 0], [0, 1], [16, 2], [8, 1], [0, 0], [0, 0]],
  'lower': 1},
 {'edge': [1, '011011', '011011'], 'predecessor_affine': [[6, 0], [0, 0]], 'lower': 1},
 {'edge': [1, '011011', '100100'],
  'predecessor_affine': [[8, 0], [2, 0], [0, 0], [0, 0]],
  'lower': 1},
 {'edge': [1, '011011', '111100'],
  'predecessor_affine': [[8, 0], [4, 1], [0, 0], [0, 0]],
  'lower': 1}]


def affine_add(x,y,carry,lower,certificate):
    digits=[];carries=[carry]
    for u,v in zip(x,y):
        total=(u[0]+v[0],u[1]+v[1]+carry)
        carry=(lower*total[0]+total[1])//(16*lower+3)
        assert carry in (0,1)
        digit=(total[0]-16*carry,total[1]-3*carry)
        audit_digit(digit,lower,certificate)
        digits.append(digit);carries.append(carry)
    return tuple(digits),carry,tuple(carries)


def audit_digit(digit,lower,certificate):
    complement=(16-digit[0],2-digit[1])
    for expression in (digit,complement):
        assert expression[0]>=0 and lower*expression[0]+expression[1]>=0
    certificate.add((lower,digit,complement))


def affine_summary(word,lower,certificate):
    bits=[];traces=[]
    for alpha in (0,1):
        v,e,first=affine_add(word,word[::-1],alpha,lower,certificate)
        bits.append(e);second=[]
        for beta in (0,1):
            _,eta,carries=affine_add(v,v[::-1],beta,lower,certificate)
            bits.append(eta);second.append(carries)
        traces.append(dict(first=first,second=second))
    return ''.join(map(str,bits)),traces


def affine_q(word,lower,certificate):
    v,e,first=affine_add(word,word[::-1],0,lower,certificate)
    assert e==0
    z,eta,second=affine_add(v,v[::-1],1,lower,certificate)
    return z+((0,eta),),dict(first=first,second=second)


def expected_edges():
    edges={(p,s,d) for p,rows in RELATION.items() for s,ds in rows.items()
           if s in (J_EVEN if p==0 else J_ODD) for d in ds}
    assert len(edges)==39
    excluded={(p,'000011',d) for p in (0,1) for d in ('011000','011011','100100')}
    excluded|={(1,s,'001011') for s in ('000000','011011')}
    assert excluded<=edges
    return edges-excluded,excluded


def affine_certificates():
    expected,_=expected_edges();edges=set();certificate=set();records=[]
    for rec in RECIPES:
        edge=tuple(rec['edge']);word=tuple(map(tuple,rec['predecessor_affine']));lower=rec['lower']
        assert (len(word)+1)%2==edge[0]
        for digit in word:audit_digit(digit,lower,certificate)
        y,q1=affine_q(word,lower,certificate)
        s,summary1=affine_summary(y,lower,certificate)
        z,q2=affine_q(y,lower,certificate)
        d,summary2=affine_summary(z,lower,certificate)
        assert (s,d)==edge[1:] and edge not in edges
        edges.add(edge)
        finite=[]
        for t in range(1,lower):
            b=16*t+3;x=tuple(a*t+c for a,c in word)
            yy=integer_q(x,b);zz=integer_q(yy,b)
            assert (integer_summary(yy,b),integer_summary(zz,b))==edge[1:]
            finite.append(dict(t=t,predecessor=x,source=yy,target=zz))
        records.append(dict(edge=edge,lower_parameter=lower,predecessor=word,
                            source=y,target=z,q1=q1,q2=q2,
                            source_summary=summary1,target_summary=summary2,
                            finite_prefix=finite))
    assert edges==expected
    return dict(witness_count=len(records),records=records,
                digit_range_inequalities=[dict(lower=t,digit=d,complement=c)
                                          for t,d,c in sorted(certificate)])


def profile_controls():
    expected,_=expected_edges();seen=set();counts=[]
    for base,maxwidth in ((19,6),(35,4),(51,3)):
        profiles=twosteps=larger=0
        for width in range(1,maxwidth+1):
            for word in radial_words(base,width):
                profiles+=1
                m=(base-1)//2
                uniform=(width%2==0 and all(word[j]+word[-1-j]==m for j in range(width//2)))
                assert (integer_summary(word,base)=='001011')==uniform
                value=integer_value(word,base)+integer_value(word[::-1],base)+1
                image=integer_digits(value,width+1,base)
                target=integer_q(image,base)
                if target is not None:
                    key=((width+1)%2,integer_summary(image,base),integer_summary(target,base))
                    assert key in expected
                    larger+=1
                image=integer_q(word,base)
                if image is None:continue
                target=integer_q(image,base)
                if target is None:continue
                key=((width+1)%2,integer_summary(image,base),integer_summary(target,base))
                assert key in expected
                seen.add(key);twosteps+=1
        counts.append(dict(base=base,max_predecessor_width=maxwidth,
                           complete_profiles=profiles,defined_two_step_profiles=twosteps,
                           larger_image_successor_checks=larger))
    assert seen==expected
    parameters=(1,2,3,16,10**18);checks=0
    for t in parameters:
        base=16*t+3
        for rec in RECIPES:
            x=tuple(a*t+c for a,c in rec['predecessor_affine'])
            y=integer_q(x,base);z=integer_q(y,base)
            assert (integer_summary(y,base),integer_summary(z,base))==tuple(rec['edge'][1:])
            checks+=1
    return dict(complete_profiles=counts,all31_edges_observed=True,
                selected_parameters=parameters,selected_integer_witness_checks=checks)


def main():
    expected,excluded=expected_edges()
    report=dict(status='passed',scope='b=16t+3, integer t>=1; positive predecessor width',
                exact_one_predecessor_edges=sorted(expected),removed_edges=sorted(excluded),
                edge_counts={str(p):sum(e[0]==p for e in expected) for p in (0,1)},
                universal_affine_certificate=affine_certificates(),
                independent_integer_controls=profile_controls(),
                arbitrary_path_attainment_asserted=False,
                exact_deeper_predecessor_relation_asserted=False,
                universal_D4_return_exclusion_asserted=False)
    paths=(NOTE,SCRIPT,'docs/odd-summary-successor-language.md',
           'scripts/verify_odd_summary_successor_language.py',
           'docs/inner-carry-summary-monoid.md',
           'scripts/verify_inner_carry_summary_monoid.py')
    report['source_sha256']={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],edge_counts=report['edge_counts'],
                         witnesses=report['universal_affine_certificate']['witness_count'],
                         controls=report['independent_integer_controls']),indent=2))


if __name__=='__main__':main()
