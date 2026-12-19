"""Check affine digits, fixed-carry pumping, and actual center trajectories."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from scripts.validate_binary_guarded_returns import preserve
from scripts.validate_critical_odd_growth import literal_q

CHECKPOINT = 'results/realization_checkpoint_verification.json'
CHECKPOINT_SHA = '2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa'
CERTIFICATE = 'results/odd_late_center_words_certificate.json.gz'
REPORT = 'results/odd_late_center_words_validation.json'
PRIOR = 'results/odd_late_critical_certificate.json.gz'
BOUND_FILES = {CHECKPOINT, PRIOR, 'results/odd_late_critical_validation.json',
    'lychrelf/odd_late_center_words.py','scripts/certify_odd_late_center_words.py',
    'scripts/validate_odd_late_center_words.py','tests/test_odd_late_center_words.py',
    'docs/odd-late-center-words.md','docs/odd-late-critical.md',
    'lychrelf/auxiliary_stationary_rays.py','scripts/validate_critical_odd_growth.py',
    'scripts/validate_binary_guarded_returns.py','scripts/validate_binary_flexible_returns.py'}


def coefficients(form):
    assert isinstance(form,list) and len(form)==3 and all(type(x) is int for x in form)
    return form


def cone_nonnegative(form, parity):
    a,b,c=coefficients(form)
    # The coordinates are h-2k-(4+parity) and k-(4+parity).
    direction_h=a
    direction_k=2*a+b
    corner=a*(3*(4+parity))+b*(4+parity)+c
    return min(direction_h,direction_k,corner)>=0


def digit(form,parity):
    a,b,c=coefficients(form)
    assert cone_nonnegative(form,parity)
    assert cone_nonnegative([4-a,-b,-2-c],parity)


def evaluate(form,h,k):
    return sum(a*b for a,b in zip(form,(h,k,1)))


def expected_stack(parity):
    return ([[0,0,0,0,[1,1,0]], [0,1,1,0,[0,0,0]], [0,0,1,1,[0,0,1]]]
            if parity==0 else
            [[0,1,1,1,[3,1,0]], [1,0,1,1,[0,0,1]], [0,0,1,1,[0,0,1]]])


def initial_word(parity,n):
    if n==1:
        return [[1 if parity==0 else 3,0,-1]]
    return ([[2,0,-1]]+[[0,0,0]]*(n-1) if parity==0 else
            [[4,0,-2]]*(n-1)+[[2,0,0]])


def verify_addition(record,source,initial,terminal,parity):
    assert record['input']==source
    target,carry=record['output'],record['carries']
    assert len(target)==len(source) and len(carry)==len(source)+1
    assert all(type(c) is int and c in (0,1) for c in carry)
    assert carry[0]==initial and carry[-1]==terminal
    for i,(low,high,out) in enumerate(zip(source,reversed(source),target)):
        digit(low,parity);digit(high,parity);digit(out,parity)
        # Check low+high+incoming = output + b*outgoing coefficientwise.
        assert [low[0]+high[0],low[1]+high[1],low[2]+high[2]+carry[i]] == \
               [out[0]+4*carry[i+1],out[1],out[2]-carry[i+1]]
    return target


def verify_case(case,parity):
    n=case['center_length']
    assert type(n) is int and 1<=n<=12
    assert len(case['stages'])==4 and len(case['rows'])==3
    current=initial_word(parity,n)
    assert case['stages'][0]==current
    for j,(row,q) in enumerate(zip(case['rows'],expected_stack(parity))):
        first=verify_addition(row['first'],current,q[0],q[1],parity)
        second=verify_addition(row['second'],first,q[2],q[3],parity)
        current=second+[q[4]]
        assert current==case['stages'][j+1] and len(current)==n+j+1
        for form in current:digit(form,parity)
    return sum(2*len(row['first']['input']) for row in case['rows'])


def verify_pumping(record,case,parity):
    assert record['center_length']==case['center_length']==12
    assert record['extra_repetitions_minimum']==0 and record['insertion_index']==6
    assert len(record['addition_loops'])==6
    position=6
    additions=[entry for row in case['rows'] for entry in (row['first'],row['second'])]
    for loop,entry in zip(record['addition_loops'],additions):
        source,target,carries=entry['input'],entry['output'],entry['carries']
        symbol,emitted,carry=loop['input_symbol'],loop['output_symbol'],loop['fixed_carry']
        assert symbol==source[position] and emitted==target[position]
        assert type(carry) is int and carry==carries[position] and carry in (0,1)
        lo,hi=min(position,len(source)-position),max(position,len(source)-position)
        assert all(x==symbol for x in source[lo:hi])
        assert all(x==emitted for x in target[lo:hi])
        assert [2*symbol[0],2*symbol[1],2*symbol[2]+carry] == \
               [emitted[0]+4*carry,emitted[1],emitted[2]-carry]
        digit(symbol,parity);digit(emitted,parity)
    # The inserted symbols must agree between successive addition passes.
    loops=record['addition_loops']
    for left,right in zip(loops,loops[1:]):
        assert left['output_symbol']==right['input_symbol']
    return len(loops)


def center_accepted(k,z):
    b,h=3*2**k-1,3*2**(k-2)
    word=[z]
    for a,d,e,f,p in expected_stack(k%2):
        for incoming,wanted in ((a,d),(e,f)):
            output=[]
            for i in range(len(word)):
                raw=word[i]+word[-i-1]+incoming
                output.append(raw%b)
                incoming=int(raw>=b)
            if incoming!=wanted:return False
            word=output
        word.append(evaluate(p,h,k))
    return True


def verify_data(data,prior):
    assert data['schema']=='odd-late-center-words-v1'
    assert data['base_scope']=='stationary-positive b=3*2**k-1, k>=4'
    assert data['actual_first_entry_time']==3 and data['all_initial_widths']=='n>=2*L+1'
    assert data['every_positive_center_length_realized'] is True
    assert data['one_digit_classification_scope']=='the prescribed three terminal carry states'
    for flag in ('global_minimum_width_asserted','uniform_maximum_delay_asserted',
                 'arbitrary_Q_termination_asserted','ordinary_lychrel_existence_asserted'):
        assert data[flag] is False
    assert len(data['families'])==2
    columns=loops=0
    for parity,family in enumerate(data['families']):
        assert family['exponent_parity']==parity
        assert family['minimum_exponent']==4+parity and family['h_minus_twice_k_minimum']==4+parity
        assert family['terminal_stack']==expected_stack(parity)
        expected_interval=('h-floor((k+2)/4) <= z <= h-1' if parity==0 else
                           '3*h-1 <= z <= 13*h/4-floor((k+11)/4)')
        assert family['one_digit_interval']==expected_interval
        assert [case['center_length'] for case in family['cases']]==list(range(1,13))
        columns+=sum(verify_case(case,parity) for case in family['cases'])
        loops+=verify_pumping(family['pumping'],family['cases'][-1],parity)
    assert [row['exponent'] for row in data['one_digit_controls']]==list(range(4,11))
    for row in data['one_digit_controls']:
        k=row['exponent'];b,h=3*2**k-1,3*2**(k-2)
        lo,hi=(h-(k+2)//4,h-1) if k%2==0 else (3*h-1,13*h//4-(k+11)//4)
        assert row['base']==row['checked_digits']==b and row['accepted_interval']==[lo,hi]
        assert row['accepted_digits']==[z for z in range(b) if center_accepted(k,z)]==list(range(lo,hi+1))
    chains={row['exponent']:row for row in prior['complete_controls']}
    terminals={row['exponent']:row for row in prior['finite_center_controls']}
    assert [(r['exponent'],r['center_length']) for r in data['literal_controls']]==[(k,n) for k in (8,9,10) for n in (1,2,3,12,17)]
    for row in data['literal_controls']:
        k,n=row['exponent'],row['center_length'];chain=chains[k]
        b,h,L=chain['base'],3*2**(k-2),chain['pair_count']
        expected=[[q[0],q[1],q[2],q[3],evaluate(q[4],h,k)] for q in expected_stack(k%2)]
        assert terminals[k]['terminal_stack']==expected
        assert row['source_width']==2*L+n and row['first_entry_time']==3
        case=data['families'][k%2]['cases'][min(n,12)-1]
        words=[]
        for word in case['stages']:
            current=word[:6]+[word[6]]*(n-12)+word[6:] if n>12 else word
            words.append([evaluate(form,h,k) for form in current])
        outer=chain['third_word'];low=[min(x,b-1) for x in outer]
        digits=low+words[0]+[x-y for x,y in zip(outer,low)][::-1]
        assert len(row['digit_states'])==4
        for t,prefix in enumerate(('third_word','second_word','intermediate_word','stationary_word')):
            assert row['digit_states'][t]==digits and len(digits)==2*L+n+t
            assert digits[L:len(digits)-L]==words[t]
            assert [digits[i]+digits[-i-1] for i in range(L)]==chain[prefix]
            assert (chain[prefix]==chain['stationary_word'])==(t==3)
            if t<3:digits=literal_q(digits,b);assert digits is not None
    return {'affine_cases':24,'affine_addition_columns':columns,'unbounded_pumping_loops':loops,
            'one_digit_bases':7,'one_digit_candidates_checked':sum(r['checked_digits'] for r in data['one_digit_controls']),
            'literal_sources':15,'literal_maps':45,'imports_new_producer_arithmetic':False}


def main():
    raw=(ROOT/CERTIFICATE).read_bytes();data=json.loads(gzip.decompress(raw))
    assert data['checkpoint']==CHECKPOINT and data['checkpoint_sha256']==CHECKPOINT_SHA
    assert sha256((ROOT/CHECKPOINT).read_bytes()).hexdigest()==CHECKPOINT_SHA
    assert preserve(json.loads((ROOT/CHECKPOINT).read_text()))==data['preserved_non_overview_bindings']==3480
    assert set(data['source_hashes'])==BOUND_FILES
    for name,digest in data['source_hashes'].items():assert sha256((ROOT/name).read_bytes()).hexdigest()==digest,name
    prior_raw=(ROOT/PRIOR).read_bytes();prior=json.loads(gzip.decompress(prior_raw))
    validation=json.loads((ROOT/'results/odd_late_critical_validation.json').read_text())
    assert validation['status']=='odd_late_critical_independently_verified'
    assert validation['certificate_sha256']==sha256(prior_raw).hexdigest()
    metrics=verify_data(data,prior)
    report={'status':'odd_late_center_words_independently_verified','certificate':CERTIFICATE,
        'certificate_sha256':sha256(raw).hexdigest(),'checkpoint':CHECKPOINT,'checkpoint_sha256':CHECKPOINT_SHA,
        'preserved_non_overview_bindings':3480,**metrics,
        **{key:data[key] for key in ('actual_first_entry_time','all_initial_widths',
          'every_positive_center_length_realized','one_digit_classification_scope',
          'global_minimum_width_asserted','uniform_maximum_delay_asserted',
          'arbitrary_Q_termination_asserted','ordinary_lychrel_existence_asserted')}}
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))


if __name__=='__main__':main()
