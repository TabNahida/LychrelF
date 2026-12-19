"""A finite carry proof obstructing stationary-S growth cycles for Q in base 19.

The obstruction concerns S=(16,23,9). It does not assert that every finite
Q orbit terminates, or exclude other forms of self-similarity.
"""
from itertools import product
import random

S = (16,23,9)
T = tuple(product((7,16),(23,32),(0,9)))


def reverse(value,width):
    assert 0 <= value < 19**width
    result=0
    for _ in range(width):
        value,digit=divmod(value,19)
        result=19*result+digit
    return result


def q(value,width):
    first=value+reverse(value,width)
    return None if first>=19**width else (first+reverse(first,width)+1,width+1)


def construct(pattern,center=0,width=0):
    total_width=width+2*len(pattern)
    value=center*19**len(pattern)
    for i,symbol in enumerate(pattern):
        low=min(symbol,18)
        value+=low*19**i+(symbol-low)*19**(total_width-1-i)
    return value,total_width


def prefix(value,width,pairs):
    assert 2*pairs<=width
    return tuple(value//19**i%19+value//19**(width-1-i)%19 for i in range(pairs))


def radial_code(value,width):
    answer=0;place=1
    for symbol in prefix(value,width,width//2):
        answer+=place*symbol;place*=37
    if width%2:answer+=place*(value//19**(width//2)%19)
    return answer


def decode(code,width):
    pattern=[]
    for _ in range(width//2):
        code,symbol=divmod(code,37);pattern.append(symbol)
    return construct(pattern,code,width%2)


def column_transitions(state,symbol):
    """Two first-addition columns, then two second-addition columns.

    State is (c_low,c_high,d_low,d_high,pending_high_output).
    The emitted pair has width one greater than the source word, hence
    the delayed high output. Every bit carry is explicitly enumerated.
    """
    c_low,c_high,d_low,d_high,pending=state
    next_c_low,z_low=divmod(symbol+c_low,19)
    answers=[]
    for next_c_high,next_d_high in product((0,1),repeat=2):
        z_high=symbol+next_c_high-19*c_high
        if not 0<=z_high<19:continue
        next_d_low,y_low=divmod(z_low+z_high+d_low,19)
        y_high=z_low+z_high+next_d_high-19*d_high
        if 0<=y_high<19:
            answers.append((y_low+pending,(next_c_low,next_c_high,next_d_low,next_d_high,y_high)))
    return answers


def preimage_paths(output):
    paths={((0,0,1,carry,carry),()) for carry in (0,1)}
    for required in output:
        paths={(target,word+(symbol,)) for state,word in paths for symbol in range(37)
               for emitted,target in column_transitions(state,symbol) if emitted==required}
    return sorted(paths)


def preimage_certificate():
    rows=[]
    for output in T:
        paths=preimage_paths(output)
        assert (len(paths)==16) if output==S else not paths
        if output==S:assert {word for _,word in paths}==set(T)
        rows.append({'output_prefix':output,'paths':[{'state':state,'input_prefix':word} for state,word in paths]})
    central=[]
    for output in product((7,16),(23,32)):
        paths=preimage_paths(output);closures=[]
        for state,word in paths:
            for center in range(19):
                high_z,z=divmod(2*center+state[0],19)
                high_f,y=divmod(2*z+state[2],19)
                if (high_z,high_f)==(state[1],state[3]):
                    closures.append({'state':state,'input_prefix':word,'center_digit':center,
                                     'last_output_pair':y+state[4]})
        assert all(row['last_output_pair'] not in (0,9) for row in closures)
        central.append({'output_first_two_pairs':output,'paths_after_two':len(paths),
                        'closures':closures,'possible_last_pairs':sorted({r['last_output_pair'] for r in closures})})
    return {'source_width_at_least_six':rows,'source_width_five_central_closure':central,
            'Q_image_intersection_T_only_S':True,'preimage_S_prefixes_exactly_T_as_necessary_paths':True,
            'source_width_five_cannot_output_T':True,'unclosed_paths_used_as_sufficiency':False}


def block_constants():
    rows=[]
    for pattern in T:
        a=sum(s*19**i for i,s in enumerate(pattern))
        b=sum(s*19**i for i,s in enumerate(pattern[::-1]))
        carry,low=divmod(a+reverse(b,3)+1,19**3)
        high,remainder=divmod(b+reverse(a,3),19)
        assert carry==int(pattern[-1]==9) and remainder==1-carry
        assert prefix(low+19**4*high,7,3)==S
        for e in (0,1):
            assert reverse(b+e,3)==reverse(b,3)+361*e
            assert low+361*e<19**3
            assert prefix(low+361*e+19**4*high,7,3)==S[:-1]+(9+e,)
        rows.append({'input_prefix':pattern,'A':a,'B':b,'low_output':low,'high_output':high,
                     'low_carry':carry,'high_remainder':remainder})
    return rows


def literal_controls():
    branches=[0,0];shift_defined=shift_failed=0
    for width in range(4):
        power=19**width
        for center in range(power):
            overflow,h=divmod(center+reverse(center,width),power)
            for pattern in T:
                result=q(*construct(pattern,center,width))
                assert result is not None
                assert prefix(*result,3)==S[:-1]+(9+overflow,)
                actual=result[0]//19**3%19**(width+1)
                expected=h+reverse(h,width)+overflow*power
                expected+=1 if pattern[-1]==9 else power
                assert actual==expected
                branches[overflow]+=1
            z=q(center,width)
            if z is None:continue
            f=(z[0]+power-1,z[1]);following=q(*f)
            if following is None:shift_failed+=1
            else:
                shift_defined+=1
                assert prefix(*f,f[1]//2)==prefix(*z,z[1]//2)
                if f[1]%2:assert f[0]//19**(f[1]//2)%19==z[0]//19**(z[1]//2)%19
                assert following==q(*z)
    rng=random.Random(20261019);strips=0
    for _ in range(1000):
        width=rng.randrange(16);center=rng.randrange(19**width)
        pattern=T[rng.randrange(8)];outer=construct(pattern,center,width);inner=(center,width)
        for step in range(1,37):
            outer=q(*outer)
            inner=q(*inner) if inner is not None else None
            if outer is None:break
            if step>=2 and prefix(*outer,3)==S:
                assert inner is not None
                assert outer[0]//19**3%19**inner[1]==inner[0]
                strips+=1
    return {'T_identity_controls':sum(branches),'T_identity_branch_counts':branches,
            'literal_center_width_range':[0,3],'shift_defined_controls':shift_defined,
            'shift_failed_controls':shift_failed,'random_seed':20261019,
            'random_sources':1000,'random_maximum_center_width':15,'random_time_bound':36,
            'successful_temporal_strips_checked':strips}


def longer_return_examples():
    rows=[]
    for blocks,center,width in ((2,0,0),(3,2,1)):
        state=construct(S*blocks,center,width);initial=state;single=[]
        for step in range(1,6*blocks+1):
            state=q(*state);assert state is not None
            if step%6==0:
                stripped=step//6
                assert prefix(*state,3*stripped)==S*stripped
                residual_width=state[1]-6*stripped
                value=state[0]//19**(3*stripped)%19**residual_width
                single.append({'maps':step,'residual_width':residual_width,'residual_value':value,
                               'radial_code':radial_code(value,residual_width)})
        rows.append({'blocks':blocks,'source_width':initial[1],'source_value':initial[0],
                     'source_radial_code':radial_code(*initial),'six_map_factorization':single,
                     'final_value':state[0],'final_width':state[1]})
    return rows


def analyze_search(rows):
    reports=[]
    for row in rows:
        width=row['width'];count=37**(width//2)*(19 if width%2 else 1)
        assert row['radial_centers']==count
        assert len(row['failure_counts_by_step'])==6*row['maximum_blocks']
        assert sum(row['failure_counts_by_step'])+row['returns'][-1]['survivors']==count
        adjacency={};returns=[]
        for ret in row['returns']:
            blocks=ret['blocks'];steps=6*blocks
            assert ret['successful_maps']==steps
            assert ret['survivors']==count-sum(row['failure_counts_by_step'][:steps])
            if width<6*blocks:assert not ret['edges']
            for source,target,mask in ret['edges']:
                state=decode(source,width);actual_mask=0
                for step in range(1,steps+1):
                    state=q(*state);assert state is not None
                    if step%6==0:
                        k=step//6
                        if prefix(*state,3*k)==S*k and step<steps:actual_mask|=1<<(k-1)
                assert actual_mask==mask and prefix(*state,3*blocks)==S*blocks
                center=state[0]//19**(3*blocks)%19**width
                assert radial_code(center,width)==target
                adjacency.setdefault(source,[]).append((target,blocks))
            returns.append({'blocks':blocks,'survivors':ret['survivors'],'edges':len(ret['edges'])})
        ranks={};active=set()
        def rank(node):
            if node in ranks:return ranks[node]
            assert node not in active,'growth cycle contradicts the obstruction theorem'
            active.add(node)
            value=max([0]+[weight+rank(target) for target,weight in adjacency.get(node,[])])
            active.remove(node);ranks[node]=value
            return value
        maximum=max([0]+[rank(source) for source in adjacency])
        assert maximum<=width//6
        reports.append({'width':width,'radial_centers':count,'returns':returns,
                        'union_graph_acyclic':True,'maximum_path_block_weight':maximum})
    return reports
