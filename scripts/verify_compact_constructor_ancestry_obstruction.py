#!/usr/bin/env python3
"""Image-prefix inequality and a compact-constructor ancestry obstruction."""
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
NOTE = 'docs/compact-constructor-ancestry-obstruction.md'
SCRIPT = 'scripts/verify_compact_constructor_ancestry_obstruction.py'
REPORT = 'results/compact_constructor_ancestry_obstruction.json'
FROZEN = 'results/compact_unbounded_critical_jumps.json'
ROOTS = ((0,0,1,0,0), (0,0,1,1,1))


def difference(a, b):
    return tuple(x-y for x,y in zip(a,b))


def positive(expression, lower, strict=False):
    slope, constant = expression
    assert slope >= 0 and slope*lower+constant >= int(strict)
    return dict(expression=expression, domain_lower=lower,
                value_at_lower=slope*lower+constant, strict=strict)


def uniform_certificates():
    # m=2s+1, b=4s+3. Tuples are coefficient and constant in s.
    base = (4,3)
    A0,A1,A2 = (3,0),(3,5),(7,-5)
    compact = {
        'parameter':'m=2s+1, integer s>=5', 'base':base,
        'pairs':[A0,A1,A2], 'delta':(0,5),
        'head_lower':positive(difference(A0,(0,2)),5),
        'head_upper':positive(difference((4,1),A0),5),
        'delta_upper':positive(difference((4,-1),(0,5)),5),
        'pair_bounds':[[positive(a,5),positive(difference((8,4),a),5)] for a in (A0,A1,A2)],
        'image_upper_violation':positive(difference(A2,(4,9)),5,True)}
    filters = []
    for f0,f1,f2 in product((0,1),repeat=3):
        pairs = [(1+2*f0,-1+f0),(1+2*f1,4+f1),(5+2*f2,-6+f2)]
        delta = difference(pairs[1],pairs[0])
        if f0 == f1:
            assert delta == (0,5)
            reason = 'third pair exceeds image bound at delta=5'
            violation = difference(pairs[2],(4,9))
        elif (f0,f1) == (1,0):
            reason = 'second low digit upper bound is negative'
            violation = (-delta[0],-delta[1]-2)
        elif f2 == 1:
            assert delta == (2,6)
            reason = 'third pair exceeds image bound at delta=m+5'
            violation = difference(pairs[2],(6,10))
        else:
            reason,violation = 'not excluded; necessity only',None
        entry = dict(bits=(f0,f1,f2),pairs=pairs,delta=delta,reason=reason,
                     head_bounds=[positive(difference(pairs[0],(0,2)),16),
                                  positive(difference((4,1),pairs[0]),16)])
        if (f0,f1)!=(1,0):
            entry['delta_bounds']=[positive(difference(delta,(0,1)),16),
                                   positive(difference((4,-1),delta),16)]
        if violation is not None:
            entry['strict_violation'] = positive(violation,16,True)
        else:
            assert (f0,f1,f2)==(0,1,0)
        filters.append(entry)
    # All target normalized values are strictly interior, and both nonzero
    # second-carry shifts miss [-1,b]. This justifies the three fixed pairs.
    normalized = [(2,-2),(2,9),(2,-17)] # m-3,m+8,m-18
    normalized_checks = []
    for rho in normalized:
        normalized_checks.append(dict(rho=rho,
            above_zero=positive(rho,16,True),
            below_b_minus_one=positive(difference((4,2),rho),16,True),
            positive_shift_exceeds_b=positive((rho[0],rho[1]+1),16,True),
            negative_shift_below_minus_one=positive(difference((4,3),rho),16,True)))
    return dict(compact_obstruction=compact,alternative_filter=filters,
                forced_normalized_checks=normalized_checks,
                surviving_bits=[0,1,0],surviving_bits_claim='necessary, not sufficient')


def reversal(value,width,base):
    result=0
    for _ in range(width):
        value,digit=divmod(value,base)
        result=result*base+digit
    assert value==0
    return result


def digits(value,width,base):
    result=[]
    for _ in range(width):
        value,digit=divmod(value,base)
        result.append(digit)
    assert value==0
    return result


def complete_image_controls():
    records=[]
    for base in (5,6,7,9):
        checked=0
        for value in range(base**5):
            word=digits(value+reversal(value,5,base)+1,6,base)
            A0,A1,A2=(word[i]+word[-1-i] for i in range(3))
            delta=A1-A0
            if 2<=A0<=base-2 and 1<=delta<=base-4:
                assert delta<=A2<=base+delta+1
                checked+=1
        assert checked
        records.append(dict(base=base,preimage_width=5,image_width=6,
                            all_preimages=base**5,hypothesis_matches=checked))
    return records


def raw_inverse(base,state,output):
    a,d,e,f,pending=state
    answer=set()
    for A,D,E,F in product((0,1),repeat=4):
        twice=output-pending-a-D-e+base*(A+d+E)
        if twice%2:
            continue
        x=twice//2
        u,v=x+a-base*A,x+D-base*d
        low,high=u+v+e-base*E,u+v+F-base*f
        if 0<=x<=2*base-2 and all(0<=z<base for z in (u,v,low,high)):
            assert low+pending==output
            answer.add((x,(A,D,E,F,high)))
    return tuple(sorted(answer))


def bounded_raw_controls():
    records=[]
    for m in (33,35,65,1277):
        base=2*m+1
        target=(m-2,2*m+5,2*m-10)
        paths=[(q,(),()) for q in ROOTS]
        for output in target:
            following=[]
            for q,word,bits in paths:
                for x,z in raw_inverse(base,q,output):
                    assert z[2]==q[3] and z[0]==q[1]
                    following.append((z,word+(x,),bits+(q[3],)))
            paths=following
        distinct=sorted({(word,bits) for _,word,bits in paths})
        assert len(distinct)==8
        surviving=[]
        for word,bits in distinct:
            expected=((m-3)//2+m*bits[0],(m+7)//2+m*bits[1],(5*m-17)//2+m*bits[2])
            assert word==expected
            A0,A1,A2=word
            delta=A1-A0
            assert 2<=A0<=base-2
            if delta+2<0:
                continue
            assert 1<=delta<=base-4
            if A2>base+delta+1:
                continue
            surviving.append(bits)
        assert surviving==[(0,1,0)]
        records.append(dict(base=base,target=target,raw_words_and_bits=distinct,
                            surviving_bits=surviving,actual_image_attainment_asserted=False))
    return records


def frozen_compact_controls():
    frozen=json.loads((ROOT/FROZEN).read_text())
    rows=[]
    for old in frozen['controls']:
        m,base=old['half_base'],old['base']
        expected=((3*m-3)//2,(3*m+7)//2,(7*m-17)//2)
        assert tuple(old['source_pair_prefix'][:3])==expected
        word=old['words_low_first'][0]
        assert tuple(word[i]+word[-1-i] for i in range(3))==expected
        assert expected[2]>base+6
        rows.append(dict(nu=old['nu'],base=base,source_width=len(word),first_three_pairs=expected,
                         image_bound=base+6,violation=expected[2]-base-6))
    return rows


def main():
    sources=(NOTE,SCRIPT,FROZEN,'docs/compact-unbounded-critical-jumps.md',
             'docs/odd-summary-image-provenance.md','docs/critical-prefix-two-predecessor-projection.md')
    report=dict(status='passed',uniform_certificates=uniform_certificates(),
                complete_image_controls=complete_image_controls(),
                bounded_raw_inverse_controls=bounded_raw_controls(),
                frozen_compact_prefix_controls=frozen_compact_controls(),
                all_splits_and_centers_of_constructor_prefix_excluded=True,
                all_third_predecessors_of_compact_intermediate_excluded=False,
                surviving_filter_asserted_realizable=False,arbitrary_ancestral_depth_bounded=False,
                ordinary_lychrel_claim_asserted=False,
                source_sha256={p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources})
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status='passed',uniform_excluded_bit_patterns=7,
                          complete_image_inputs=sum(r['all_preimages'] for r in report['complete_image_controls']),
                          image_hypothesis_matches=sum(r['hypothesis_matches'] for r in report['complete_image_controls']),
                          raw_inverse_control_bases=len(report['bounded_raw_inverse_controls']),
                          frozen_compact_controls=len(report['frozen_compact_prefix_controls'])),indent=2))


if __name__=='__main__':
    main()
