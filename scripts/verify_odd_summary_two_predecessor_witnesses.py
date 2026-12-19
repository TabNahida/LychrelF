"""Three-step certificates for the sharp union of two-predecessor edges."""
from hashlib import sha256
from pathlib import Path
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.verify_odd_summary_successor_language import integer_q,integer_summary
from scripts.verify_odd_summary_image_provenance import expected_edges
NOTE='docs/odd-summary-two-predecessor-witnesses.md'
SCRIPT='scripts/verify_odd_summary_two_predecessor_witnesses.py'
REPORT='results/odd_summary_two_predecessor_witnesses.json'
FAMILIES=(
    dict(name='A',base=(16,3),lower=8,t_parameter=(1,0),
         initial=((6,-1),(16,2),(2,-4),(8,2),(0,0),(4,4),(0,0)),
         edge=(1,'000000','011000')),
    dict(name='B_even',base=(32,3),lower=2,t_parameter=(2,0),
         initial=((14,-1),(32,2),(32,2),(19,3),(10,-3),(14,4),(0,0)),
         edge=(1,'011011','000011')),
    dict(name='B_odd',base=(32,19),lower=2,t_parameter=(2,1),
         initial=((14,6),(32,18),(32,18),(19,13),(10,2),(14,11),(0,0)),
         edge=(1,'011011','000011')),
)

LITERAL_WITNESSES=[{'edge': [0, '000000', '000000'], 'initial': [0, 0]},
 {'edge': [0, '000000', '000011'], 'initial': [4, 18, 18, 1, 7, 0]},
 {'edge': [0, '000000', '011000'], 'initial': [5, 18, 1, 0, 8, 0]},
 {'edge': [0, '000000', '011011'], 'initial': [1, 0]},
 {'edge': [0, '000000', '100100'], 'initial': [5, 18, 8, 0]},
 {'edge': [0, '000000', '111100'], 'initial': [1, 8, 0, 0]},
 {'edge': [0, '000011', '000000'], 'initial': [1, 18, 6, 0, 4, 0]},
 {'edge': [0, '000011', '111100'], 'initial': [5, 18, 18, 7, 7, 0]},
 {'edge': [0, '011000', '100100'], 'initial': [3, 18, 3, 0, 7, 0]},
 {'edge': [0, '011011', '000000'], 'initial': [2, 0]},
 {'edge': [0, '011011', '000011'], 'initial': [6, 18, 6, 0, 7, 0]},
 {'edge': [0, '011011', '011000'], 'initial': [3, 18, 2, 0, 5, 0]},
 {'edge': [0, '011011', '011011'], 'initial': [3, 0]},
 {'edge': [0, '011011', '100100'], 'initial': [3, 18, 1, 0]},
 {'edge': [0, '011011', '111100'], 'initial': [3, 18, 4, 0]},
 {'edge': [1, '000000', '000000'], 'initial': [0]},
 {'edge': [1, '000000', '000011'], 'initial': [4, 18, 14, 7, 0]},
 {'edge': [1, '000000', '011000'], 'initial': [5, 18, 0, 14, 0, 8, 0]},
 {'edge': [1, '000000', '011011'], 'initial': [5]},
 {'edge': [1, '000000', '100100'], 'initial': [5, 13, 0]},
 {'edge': [1, '000000', '111100'], 'initial': [5, 18, 0]},
 {'edge': [1, '000011', '000000'], 'initial': [1, 18, 3, 4, 0]},
 {'edge': [1, '000011', '111100'], 'initial': [5, 18, 17, 7, 0]},
 {'edge': [1, '011000', '100100'], 'initial': [3, 17, 0]},
 {'edge': [1, '011011', '000000'], 'initial': [1]},
 {'edge': [1, '011011', '000011'], 'initial': [6, 18, 6, 2, 0, 7, 0]},
 {'edge': [1, '011011', '011000'], 'initial': [3, 18, 2, 5, 0]},
 {'edge': [1, '011011', '011011'], 'initial': [6]},
 {'edge': [1, '011011', '100100'], 'initial': [4]},
 {'edge': [1, '011011', '111100'], 'initial': [3, 10, 0]}]


def audit_digit(digit,base,lower,certificate):
    complement=(base[0]-digit[0],base[1]-1-digit[1])
    for expression in (digit,complement):
        assert expression[0]>=0 and expression[0]*lower+expression[1]>=0
    certificate.add((digit,complement))


def affine_add(x,y,carry,base,lower,certificate):
    assert len(x)==len(y) and carry in (0,1)
    digits=[];carries=[carry]
    for u,v in zip(x,y):
        total=(u[0]+v[0],u[1]+v[1]+carry)
        carry=(total[0]*lower+total[1])//(base[0]*lower+base[1])
        assert carry in (0,1)
        digit=(total[0]-carry*base[0],total[1]-carry*base[1])
        audit_digit(digit,base,lower,certificate)
        digits.append(digit);carries.append(carry)
    return tuple(digits),carry,tuple(carries)


def affine_q(word,base,lower,certificate):
    v,e,first=affine_add(word,word[::-1],0,base,lower,certificate)
    assert e==0
    y,e,second=affine_add(v,v[::-1],1,base,lower,certificate)
    return y+((0,e),),dict(first=first,second=second)


def affine_summary(word,base,lower,certificate):
    bits=[];traces=[]
    for alpha in (0,1):
        v,e,first=affine_add(word,word[::-1],alpha,base,lower,certificate)
        bits.append(e);second=[]
        for beta in (0,1):
            _,eta,trace=affine_add(v,v[::-1],beta,base,lower,certificate)
            bits.append(eta);second.append(trace)
        traces.append(dict(first=first,second=second))
    return ''.join(map(str,bits)),traces


def literal_history(initial,base,expected):
    assert initial and all(type(digit) is int and 0<=digit<base for digit in initial)
    words=[tuple(initial)]
    for _ in range(3):
        image=integer_q(words[-1],base)
        assert image is not None
        words.append(image)
    edge=(len(words[2])%2,integer_summary(words[2],base),integer_summary(words[3],base))
    assert edge==tuple(expected)
    return words


def literal_union_certificate():
    expected,_=expected_edges();expected={e for e in expected if e[1]!='001011'}
    assert len(expected)==30
    seen=set();records=[]
    for rec in LITERAL_WITNESSES:
        edge=tuple(rec['edge']);assert edge not in seen
        words=literal_history(rec['initial'],19,edge)
        seen.add(edge);records.append(dict(edge=edge,words=words))
    assert seen==expected
    return dict(base=19,exact_edges=len(seen),maximum_initial_width=max(len(r['initial']) for r in LITERAL_WITNESSES),
                records=records,source_parity_counts={str(p):sum(e[0]==p for e in seen) for p in (0,1)})


def affine_certificates():
    records=[]
    for family in FAMILIES:
        base,lower=family['base'],family['lower'];certificate=set();words=[family['initial']];maps=[]
        for digit in words[0]:audit_digit(digit,base,lower,certificate)
        for _ in range(3):
            image,trace=affine_q(words[-1],base,lower,certificate)
            words.append(image);maps.append(trace)
        source,source_trace=affine_summary(words[2],base,lower,certificate)
        target,target_trace=affine_summary(words[3],base,lower,certificate)
        assert (len(words[2])%2,source,target)==family['edge']
        records.append(dict(**family,words=words,map_carries=maps,
                            source_summary_carries=source_trace,target_summary_carries=target_trace,
                            digit_range_inequalities=[dict(digit=d,complement=c) for d,c in sorted(certificate)]))
    return records


def initial_A(t):
    return ((5,18,0,14,0,8,0) if t==1 else
            (6*t-1,16*t+2,2*t-4,8*t+2,0,4*t+4,0))


def initial_B(t):
    small={1:(6,18,6,2,0,7,0),2:(13,34,15,1,0,10,0),3:(20,50,24,1,0,13,0)}
    return small[t] if t<=3 else (7*t-1,16*t+2,16*t+2,(19*t+7)//2,5*t-3,7*t+4,0)


def finite_prefixes():
    records=[]
    for name,initial,edge,parameters in (
        ('A',initial_A,(1,'000000','011000'),range(1,8)),
        ('B',initial_B,(1,'011011','000011'),range(1,4))):
        for t in parameters:
            words=literal_history(initial(t),16*t+3,edge)
            records.append(dict(family=name,t=t,edge=edge,words=words))
    assert len(records)==10
    return records


def additional_integer_controls():
    checks=0;parameters=list(range(1,17))+[101,10**18,10**18+1]
    for t in parameters:
        literal_history(initial_A(t),16*t+3,(1,'000000','011000'))
        literal_history(initial_B(t),16*t+3,(1,'011011','000011'))
        checks+=2
    for family in FAMILIES:
        for q in (family['lower'],family['lower']+1,17,10**18):
            t=family['t_parameter'][0]*q+family['t_parameter'][1]
            base=family['base'][0]*q+family['base'][1]
            assert base==16*t+3
            word=tuple(a*q+c for a,c in family['initial'])
            assert word==(initial_A(t) if family['name']=='A' else initial_B(t))
            literal_history(word,base,family['edge']);checks+=1
    return dict(t_parameters=parameters,integer_trajectory_checks=checks,
                all_three_maps_checked=True)


def main():
    report=dict(status='passed',scope='b=16t+3, integer t>=1; source has two genuine predecessors',
                exact_union_over_bases=literal_union_certificate(),
                uniform_missing_edge_affine_certificates=affine_certificates(),
                finite_prefix_cases=finite_prefixes(),additional_integer_controls=additional_integer_controls(),
                both_previously_missing_edges_attained_in_every_base=True,
                all_30_edges_attained_in_every_base_asserted=False,
                arbitrary_path_attainment_asserted=False,
                exact_greater_predecessor_depth_asserted=False,
                universal_D4_return_exclusion_asserted=False)
    paths=(NOTE,SCRIPT,'docs/odd-summary-image-provenance.md',
           'scripts/verify_odd_summary_image_provenance.py','docs/odd-summary-successor-language.md',
           'scripts/verify_odd_summary_successor_language.py')
    report['source_sha256']={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in paths}
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'],union_edges=report['exact_union_over_bases']['exact_edges'],
                         affine_cases=len(report['uniform_missing_edge_affine_certificates']),
                         finite_cases=len(report['finite_prefix_cases']),controls=report['additional_integer_controls']),indent=2))


if __name__=='__main__':main()
