"""Compact critical jumps using digit addition, without full root cycles."""
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = 'scripts/verify_compact_unbounded_critical_jumps.py'
PAPER = 'docs/compact-unbounded-critical-jumps.md'
REPORT = 'results/compact_unbounded_critical_jumps.json'
NUS = (9,33,57,105,249)


def state(kind, pending):
    return {'A':(0,0,1,1), 'B':(0,1,1,0), 'C':(1,0,0,1)}[kind]+(pending,)


def raw_column(base, before, after, source, target):
    a,d,e,f,k = before
    A,D,E,F,K = after
    u,v = source+a-base*A, source+D-base*d
    low,high = u+v+e-base*E, u+v+F-base*f
    assert 0 <= source <= 2*base-2
    assert all(0 <= z < base for z in (u,v,low,high))
    assert low+k == target and high == K
    return u+v


def add_reversal(ds, carry, b):
    out, carries = [], [carry]
    for a,z in zip(ds,ds[::-1]):
        carry,digit = divmod(a+z+carry,b)
        assert carry in (0,1) and 0 <= digit < b
        out.append(digit)
        carries.append(carry)
    return out, carries


def q_digits(ds,b):
    first, c = add_reversal(ds,0,b)
    assert c[-1] == 0
    second, d = add_reversal(first,1,b)
    return second+[d[-1]], {'first':c,'second':d}


def radial(ds):
    return [ds[j]+ds[-1-j] for j in range(len(ds)//2)]


def modular_facts():
    signed17 = sorted({sign*pow(2,i,17)%17 for i in range(8) for sign in (-1,1)})
    minus7 = [i for i in range(6) if pow(-2,i,7)==6]
    minus17 = [i for i in range(8) if pow(-2,i,17)==16]
    assert signed17 == [1,2,4,8,9,13,15,16] and 5 not in signed17
    assert minus7 == [3] and minus17 == [4]
    assert pow(2,24,7)==pow(2,24,17)==1
    assert (5*pow(2,10,7)-3)%7 == (5*pow(2,10,17)-3)%17 == 0
    return {'signed_powers_two_mod17':signed17, 'minus_one_exponents_mod6_at7':minus7,
            'minus_one_exponents_mod8_at17':minus17,
            'period24_preserves_both_divisibilities':True}


def control(nu):
    assert nu >= 9 and (nu-9)%24 == 0
    b,m,p = 5*2**nu-5, 5*2**(nu-1)-3, nu+2
    refs = [state('A',1)]
    for i in range(1,nu):
        refs.append(state('B',b-5*2**(i-1)) if i%2 else state('C',5*2**(i-1)-1))
    refs += [state('A',m),state('A',0),state('B',b-3),state('C',5)]
    normalized = [q[4]+q[1]-q[0] for q in refs]
    S = [x+y for x,y in zip(normalized,normalized[1:])]
    second_sums = [raw_column(b,refs[i],refs[i+1],s,s) for i,s in enumerate(S)]
    assert [i for i,u in enumerate(second_sums) if u==b-1] == [nu]
    assert S[0] == b-3 and S[p] == b+2
    heights = [0]+[(-1)**i for i in range(1,p+1)]
    lifted = [r+m*h for r,h in zip(normalized,heights)]
    assert all(0 <= R < 2*m for R in lifted)
    assert lifted[nu:] == [0,m,m-1]
    assert [R%2 for R in lifted[1:]] == [0]+[1]*(nu-2)+[0,1,0]
    C = S[:p]
    C[0] -= m
    pairs,path = [],[(0,0,1,1,1)]
    for output,R in zip(C,lifted[1:]):
        a,d,_,_,_ = path[-1]
        D = (R-a)%2
        pair = (R-a-D)//2+b*d+m
        after = (d,D,1,1,R)
        raw_column(b,path[-1],after,pair,output)
        pairs.append(pair)
        path.append(after)
    assert path[-1] == (1,1,1,1,m-1)
    assert pairs[0] == (3*m-3)//2 != S[0]
    low = [min(x,b-1) for x in pairs]
    high = [x-d for x,d in zip(pairs,low)]
    words = [low+[2*m]+high[::-1]]
    maps = []
    for _ in range(2):
        ds,carry = q_digits(words[-1],b)
        words.append(ds)
        maps.append(carry)
    profiles = [radial(ds) for ds in words]
    assert profiles[1][:p] == C and profiles[2][:p] == S[:p]
    exact = [next((i for i,(a,s) in enumerate(zip(profile,S)) if a!=s),len(profile))
             for profile in profiles]
    assert exact == [0,0,p]
    centers = [ds[p:-p] for ds in words]
    assert centers == [[2*m],[2*m,m-1],[b-3,b-4,b-3]]
    assert profiles[2][p] == 2*b-6 != S[p]
    assert [len(ds) for ds in words] == [2*nu+5,2*nu+6,2*nu+7]
    return {'nu':nu,'base':b,'half_base':m,'target_pair_count':p,
            'reference_states':refs,'reference_symbols':S,'intermediate_prefix':C,
            'source_pair_prefix':pairs,'heights':heights,'lifted_rhos':lifted,
            'raw_source_path':path,'words_low_first':words,'addition_carries':maps,
            'radial_profiles':profiles,'exact_prefix_lengths':exact,'centers':centers,
            'digit_addition_columns':sum(2*len(ds) for ds in words[:2]),
            'full_root_cycle_enumerated':False}


def main():
    facts = modular_facts()
    controls = [control(nu) for nu in NUS]
    sources = (SCRIPT,PAPER,'docs/odd-interval-centers.md','docs/odd-interval-pulses.md',
               'docs/critical-prefix-two-predecessor-projection.md',
               'docs/critical-prefix-actual-two-step-attainment.md',
               'results/critical_prefix_actual_two_step_attainment.json')
    report = {'status':'compact_unbounded_critical_jumps_verified',
        'family':'nu=24*r+9, b=5*2^nu-5, integer r>=0',
        'initial_width':'2*nu+5','exact_prefix_lengths':['0','0','nu+2'],
        'unbounded_actual_image_jump_across_bases_proved':True,
        'initial_width_logarithmic_in_base':True,
        'full_root_cycle_enumerated':False,
        'modular_facts':facts,'controls':controls,
        'author_digit_Q_maps':2*len(controls),
        'author_digit_addition_columns':sum(r['digit_addition_columns'] for r in controls),
        'whole_integer_oracle_used_by_author':False,
        'unbounded_claim_inferred_from_finite_controls':False,
        'fixed_base_unbounded_jump_asserted':False,
        'short_kernel_ancestry_asserted':False,
        'finite_seed_infinite_Q_orbit_asserted':False,
        'ordinary_Lychrel_construction_asserted':False,
        'source_sha256':{p:sha256((ROOT/p).read_bytes()).hexdigest() for p in sources}}
    (ROOT/REPORT).write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'parameters':list(NUS),
        'Q_maps':report['author_digit_Q_maps'],'addition_columns':report['author_digit_addition_columns']}))


if __name__ == '__main__':
    main()
