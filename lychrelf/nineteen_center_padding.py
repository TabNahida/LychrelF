"""Exact base-nineteen center transport; finite checks accompany algebraic proofs.

All widths are retained, including leading zeros. P and Q are different
partial maps. Repeating-block identities are proved in
docs/nineteen-center-padding.md; a finite search alone is never used to
assert survival from one finite seed.
"""
from hashlib import sha256
from itertools import product
import json
import random

BASE = 19
HEADS = (
    (16,27,27,19,21,27,15,13,22,21,12,11,8,12,23,13,36),
    (16,33,35,20,8,23,30,22,16,12,12,11,20,23,15,18,27),
)
TAIL = (20,13,27)
PADDING = (16,23,9)
ALPHA_HEADS = (
    (17,8,9,1,3,9,16,13,3,3,13,11,8,12,4,14,17),
    (17,14,17,2,9,4,12,4,17,12,12,11,1,5,16,18,8),
)
V_HEADS = (
    (18,14,4,13,8,11,12,2,4,14,15,8,3,1,9,9,17),
    (9,0,16,4,2,12,12,12,16,3,12,5,9,1,17,15,17),
)
D_HEADS = (
    (15,18,18,2,6,17,12,9,8,5,6,4,17,6,9,9,17),
    (15,11,16,4,18,9,5,8,14,6,6,5,4,9,13,0,18),
)
J_ENDS = (
    (9,4,16,10,9,6,17,3,7,6,7,8,13,18,6,2,18,17,15,1),
    (9,4,17,18,13,10,3,4,6,6,15,8,5,10,18,3,15,11,16,1),
)


def _check_word(value, width):
    if type(width) is not int or width < 0:
        raise ValueError('width must be a nonnegative integer')
    if type(value) is not int or not 0 <= value < BASE**width:
        raise ValueError('value must fit its retained width')


def digits(value, width):
    """Return exactly width normalized digits, least significant first."""
    _check_word(value, width)
    answer = []
    for _ in range(width):
        value, digit = divmod(value, BASE)
        answer.append(digit)
    return tuple(answer)


def reversal(value, width):
    _check_word(value, width)
    result = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        result = BASE*result+digit
    return result


def plateau(value, width):
    """P: increment in the first addition; None denotes domain failure."""
    _check_word(value, width)
    first = value+reversal(value, width)+1
    return None if first >= BASE**width else (first+reversal(first,width), width+1)


def center_step(value, width):
    """G: the tail-preserving branch of the embedded P center."""
    _check_word(value, width)
    power = BASE**width
    first = value+reversal(value,width)+1-power
    return None if first < 0 else (17*power+first+reversal(first,width),width+1)


def auxiliary_step(value, width):
    """Q: increment in the second addition; None denotes domain failure."""
    _check_word(value, width)
    first = value+reversal(value,width)
    return None if first >= BASE**width else (first+reversal(first,width)+1,width+1)


def pad(pattern, center, center_width, rng=None):
    """Construct a legal exterior split, canonical unless an RNG is supplied."""
    _check_word(center, center_width)
    if any(type(s) is not int or not 0 <= s <= 36 for s in pattern):
        raise ValueError('radial pair sums must lie between zero and 36')
    pairs, width = len(pattern), 2*len(pattern)+center_width
    value = center*BASE**pairs
    for i, symbol in enumerate(pattern):
        low = min(symbol,18) if rng is None else rng.randint(max(0,symbol-18),min(symbol,18))
        value += low*BASE**i+(symbol-low)*BASE**(width-1-i)
    return value,width


def radial_prefix(value, width, pairs):
    _check_word(value,width)
    if type(pairs) is not int or not 0 <= pairs <= width//2:
        raise ValueError('requested radial prefix does not fit')
    word = digits(value,width)
    return tuple(word[i]+word[-1-i] for i in range(pairs))


def radial_center(value, width):
    word = digits(value,width)
    return {'width':width,'pairs':list(radial_prefix(value,width,width//2)),
            'middle':word[width//2] if width%2 else None}


def decode_radial(code, width):
    """Decode the C++ search's mixed-radix radial-center numbering."""
    if type(width) is not int or width < 0:
        raise ValueError('width must be a nonnegative integer')
    count = 37**(width//2)*(19 if width%2 else 1)
    if type(code) is not int or not 0 <= code < count:
        raise ValueError('radial code is outside the stated width')
    pattern = []
    for _ in range(width//2):
        code,symbol = divmod(code,37)
        pattern.append(symbol)
    return pad(pattern,code if width%2 else 0,width%2)


def _normalize(coefficients, initial_carry):
    carry, output, carries = initial_carry, [], [initial_carry]
    for coefficient in coefficients:
        carry,digit = divmod(coefficient+carry,BASE)
        output.append(digit)
        carries.append(carry)
    return {'coefficients':list(coefficients),'initial_carry':initial_carry,
            'digits':output,'carries':carries,'final_carry':carry}


def carry_tables():
    """Finite head computations and returning carry states for arbitrary k."""
    rows = []
    for phase in range(2):
        u_head = _normalize(HEADS[phase],1)
        v_head = _normalize(HEADS[phase][::-1],1)
        d_head = _normalize([a+b for a,b in zip(ALPHA_HEADS[phase],V_HEADS[phase][::-1])],0)
        j_head = _normalize([a+b for a,b in zip(V_HEADS[phase],ALPHA_HEADS[phase][::-1])],0)
        assert u_head['digits'] == list(ALPHA_HEADS[phase]) and u_head['final_carry'] == 1
        assert v_head['digits'] == list(V_HEADS[phase]) and v_head['final_carry'] == 0
        assert d_head['digits'] == list(D_HEADS[phase]) and d_head['final_carry'] == 1-phase
        assert j_head['digits'] == list(J_ENDS[phase][2:-1]) and j_head['final_carry'] == 1
        rows.append({'phase':phase,'alpha_head':ALPHA_HEADS[phase],'V_head':V_HEADS[phase],
                     'D_head':D_HEADS[phase],'first_tail_digit':4-phase,'J_end':J_ENDS[phase],
                     'U_head_normalization':u_head,'V_head_normalization':v_head,
                     'D_head_addition':d_head,'J_head_addition':j_head})
    repeats = {
        'U_tail':_normalize(TAIL,1),
        'V_first_tail':_normalize(TAIL[::-1],0),
        'V_repeated_tail':_normalize(TAIL[::-1],1),
        'D_repeated_tail':_normalize((3,28,17),0),
        'D_final_tail':_normalize((3,28,16),0),
        'J_first_tail':_normalize((16,28,3),0),
        'J_repeated_tail':_normalize((17,28,3),0),
    }
    samples = []
    for phase,k in product(range(2),(1,2,3,5,17)):
        pattern = HEADS[phase]+TAIL*k
        length = len(pattern); power = BASE**length
        u = sum(s*BASE**i for i,s in enumerate(pattern))
        v = sum(s*BASE**i for i,s in enumerate(pattern[::-1]))
        alpha = u+1-power
        d = alpha+reversal(v,length)
        j,remainder = divmod(v+reversal(alpha,length),BASE)
        assert digits(alpha,length) == ALPHA_HEADS[phase]+(2,14,8)*k
        assert digits(v,length) == (8,14,1)+(9,14,1)*(k-1)+V_HEADS[phase]
        assert digits(d,length) == D_HEADS[phase]+(4-phase,9)+(18,3,9)*(k-1)+(17,)
        assert digits(j,length) == (9,4,17)*(k-1)+J_ENDS[phase]
        assert remainder == 16 and d+BASE**(length-1) < power
        assert radial_prefix(d+BASE**(length+1)*j,2*length+1,length) == HEADS[1-phase]+TAIL*(k-1)+(20,13,26)
        samples.append({'phase':phase,'tail_count':k,'pair_count':length,
                        'alpha':alpha,'V':v,'D':d,'J':j})
    return {'digit_order':'least_significant_first','heads':rows,
            'returning_block_computations':repeats,'finite_sanity_instances':samples,
            'all_k_proof_basis':'finite head tables and returning carry states; document Section 3',
            'finite_samples_used_as_all_k_proof':False}


def q_block_constants():
    a = sum(s*BASE**i for i,s in enumerate(PADDING))
    b = sum(s*BASE**i for i,s in enumerate(PADDING[::-1]))
    assert (a,b,BASE**3)==(3702,6222,6859)
    assert a+reversal(b,3)+1 == BASE**3+186
    assert b+reversal(a,3) == BASE*636
    assert reversal(b+1,3)-reversal(b,3) == 361
    return {'A':a,'B':b,'K':BASE**3,'low_flank':186,'high_flank':636,
            'reversal_increment':361,'padding_source_domain_equivalence':False}


def _record(digest, row):
    digest.update((json.dumps(row,separators=(',',':'))+'\n').encode())


def padding_controls(max_width=4, random_count=1000):
    digest = sha256()
    def check(phase,k,center,width,rng=None):
        source = pad(HEADS[phase]+TAIL*k,center,width,rng)
        output,out_width = plateau(*source)
        e,h = divmod(center+reversal(center,width)+1,BASE**width)
        actual_prefix = radial_prefix(output,out_width,17+3*k)
        actual_center = output//BASE**(17+3*k) % BASE**(width+1)
        assert actual_prefix == HEADS[1-phase]+TAIL*(k-1)+(20,13,26+e)
        assert actual_center == h+reversal(h,width)+(16+e)*BASE**width
        _record(digest,[phase,k,center,width,*source,output,out_width,e])
        return e
    rows=[]
    for width in range(max_width+1):
        count=37**(width//2)*(19 if width%2 else 1)
        branches=[0,0]
        for code in range(count):
            center,_=decode_radial(code,width)
            for phase,k in product(range(2),(1,2,3,5)):
                branches[check(phase,k,center,width)]+=1
        rows.append({'center_width':width,'radial_centers':count,'controls':sum(branches),
                     'nonoverflow':branches[0],'overflow':branches[1]})
    rng=random.Random(20261019); branches=[0,0]
    for _ in range(random_count):
        width=rng.randrange(129); center=rng.randrange(BASE**width)
        phase=rng.randrange(2); k=rng.randrange(1,33)
        branches[check(phase,k,center,width,rng)]+=1
    return {'exhaustive_radial_maximum_width':max_width,'tail_counts':[1,2,3,5],
            'exhaustive':rows,'exhaustive_total':sum(row['controls'] for row in rows),
            'random_controls':{'seed':20261019,'count':random_count,'maximum_center_width':128,
                'maximum_tail_count':32,'arbitrary_exterior_digit_splits':True,
                'nonoverflow':branches[0],'overflow':branches[1]},
            'trace_digest_algorithm':'sha256','trace_digest':digest.hexdigest()}


def complement_controls(max_width=4):
    digest=sha256();rows=[]
    for width in range(max_width+1):
        count=37**(width//2)*(19 if width%2 else 1); branches=[0,0]
        for code in range(count):
            c,_=decode_radial(code,width); power=BASE**width
            q=auxiliary_step(c,width); g=center_step(power-1-c,width)
            assert (q is None)==(g is None)
            if q is not None:
                assert q==(BASE**(width+1)-1-g[0],width+1)
            wrapped=pad(PADDING,c,width)
            output,out_width=auxiliary_step(*wrapped)
            e,h=divmod(c+reversal(c,width),power)
            prefix=radial_prefix(output,out_width,3)
            inner=output//BASE**3 % BASE**(width+1)
            assert prefix==(16,23,9+e)
            assert inner==h+reversal(h,width)+1+e*power
            if not e:
                assert (inner,width+1)==q
            branches[e]+=1
            _record(digest,[c,width,q,g,output,out_width,e])
        rows.append({'center_width':width,'radial_centers':count,
                     'inner_Q_defined':branches[0],'inner_Q_undefined_outer_defined':branches[1]})
    return {'exhaustive_radial_maximum_width':max_width,'rows':rows,
            'total':sum(row['radial_centers'] for row in rows),
            'trace_digest_algorithm':'sha256','trace_digest':digest.hexdigest()}


def eight_growth_edges():
    rows=[]
    for source in product((20,29),(4,13),(27,36)):
        complemented=tuple(36-s for s in source)
        trajectories=[]
        for pattern,operation,expected in ((source,center_step,TAIL+(26,12,19)),
                                          (complemented,auxiliary_step,PADDING+(10,24,17))):
            state=pad(pattern,0,0);trajectory=[list(state)]
            for _ in range(6):
                state=operation(*state)
                assert state is not None
                trajectory.append(list(state))
            assert radial_prefix(*state,6)==expected
            trajectories.append(trajectory)
        rows.append({'G_source_radial':source,'Q_source_radial':complemented,
                     'G_trajectory':trajectories[0],'Q_trajectory':trajectories[1],
                     'G_target_residual_radial':(26,12,19),'Q_target_residual_radial':(10,24,17)})
    assert (10,24,17) not in [row['Q_source_radial'] for row in rows]
    return rows


def modular_filter():
    return {'modulus':18,'Q_step_affine':[4,1],'Q_six_steps_affine':[10,15],
            'S_digit_sum':48,'six_map_growth_edge_affine':[10,3],
            'growth_targets_odd':True,'growth_edge_increment_mod9':3,
            'growth_cycle_length_required_divisor':3,
            'same_center_q_block_return_required_q_divisor':3,
            'same_center_q_block_return_requires_odd_center':True,
            'odd_width_modulus':360,'odd_width_Q_step_affine':[4,1],
            'even_width_Q_step_affine':[40,1],'odd_width_Q_six_steps_affine':[280,321],
            'odd_width_S_padding_affine':[19,102],'odd_width_growth_edge_affine':[280,201],
            'odd_width_growth_target_mod40':1,'odd_width_same_center_return_mod40':1,
            'even_width_radial_mod40_filter_asserted':False}


def build_certificate(growth_rows, solver_diagnostics):
    """Build reproducible evidence; all unbounded conclusions have stated scope."""
    assert [row['width'] for row in growth_rows] == list(range(9))
    assert all(row['cycles']==0 for row in growth_rows)
    assert not solver_diagnostics['solver_unsat_used_as_mathematical_proof']
    return {'schema':'nineteen-center-padding-v1','base':BASE,'heads':HEADS,'tail':TAIL,
            'padding':PADDING,'all_tail_counts_proved':True,
            'all_finite_center_widths_including_zero':True,'all_legal_exterior_digit_splits':True,
            'arbitrary_finite_centers_and_digit_splits':True,
            'two_branch_identity_proved':True,'Q_distinct_from_P':True,
            'G_Q_complement_conjugacy_with_identical_domains':True,
            'padding_source_domain_equivalence':False,
            'growth_cycle_sufficient_for_infinite_compressed_plateau':True,
            'growth_cycle_found':False,'one_fixed_finite_seed_infinite_survival_asserted':False,
            'ordinary_lychrel_existence_asserted':False,'canonical_family_termination_proved':False,
            'solver_unsat_used_as_mathematical_proof':False,'unknown_used_as_exclusion':False,
            'carry_tables':carry_tables(),'q_block_constants':q_block_constants(),
            'padding_controls':padding_controls(),'complement_controls':complement_controls(),
            'eight_growth_edges':eight_growth_edges(),'modular_filter':modular_filter(),
            'growth_search':{'map':'Q','successful_maps_required':6,'output_padding_blocks':1,
                'maximum_center_width':8,'enumeration':'all radial centers, canonical digit split',
                'code_radices':[37,19],'rows':growth_rows,
                'total_inputs':sum(row['count'] for row in growth_rows),
                'total_growth_edges':sum(row['edges'] for row in growth_rows),
                'larger_center_widths_excluded':False,'other_return_durations_excluded':False,
                'eighteen_map_three_block_returns_excluded':False},
            'solver_diagnostics':solver_diagnostics}
