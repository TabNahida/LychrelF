"""Exact center returns along the selected nonstationary base-26 ray.

Solver UNSAT answers are bounded diagnostics, not independent certificates.
Every SAT model is replayed by integer arithmetic with both overflow domains.
"""
import ctypes
import ctypes.util
from hashlib import sha256
import re
import time

BASE = 26
STATES = ((0, 0, 0, 1, 13), (1, 0, 0, 1, 1))
PADDING = ((16,40,31,31,35,16,26,34,26,19,6),
           (20,12,16,24,31,28,10,19,19,15,26))
HEADS = ((7,6), (15,26))


def reverse(value, width):
    result = 0
    for _ in range(width):
        value, digit = divmod(value, BASE)
        result = BASE*result+digit
    assert value == 0
    return result


def step(value, width, phase=0, require_second_overflow=False):
    """Apply the union of both terminal carries, optionally restricting to G_q."""
    if width < 0 or not 0 <= value < BASE**width or phase not in (0, 1):
        raise ValueError('invalid retained center or phase')
    a,d,e,f,k = STATES[phase]
    power = BASE**width
    first = value+reverse(value,width)+a-d*power
    if not 0 <= first < power:
        return None
    second = first+reverse(first,width)+e
    if require_second_overflow and not f*power <= second < (f+1)*power:
        return None
    return (k-f)*power+second, width+1


def radial(value, width):
    digits=[]
    for _ in range(width):
        value,digit=divmod(value,BASE)
        digits.append(digit)
    assert value==0
    return tuple(digits[i]+digits[-1-i] for i in range(width//2)), \
        digits[width//2] if width%2 else None


def realize(pairs, middle=None):
    if any(not 0 <= s <= 50 for s in pairs) or middle is not None and not 0 <= middle < BASE:
        raise ValueError('invalid radial word')
    digits=[min(s,25) for s in pairs]+([] if middle is None else [middle])+[
        max(s-25,0) for s in reversed(pairs)]
    return sum(d*BASE**i for i,d in enumerate(digits)),len(digits)


def return_target(value, width, blocks=1, phase=0, require_second_overflow=False):
    """Return the exact residual radial center, allowing a different target."""
    if blocks < 1:
        raise ValueError('a positive block count is required')
    current=(value,width)
    for elapsed in range(22*blocks):
        current=step(*current,(phase+elapsed)%2,require_second_overflow)
        if current is None:
            return None
    pairs,middle=radial(*current)
    prefix=PADDING[phase]*blocks
    if pairs[:len(prefix)]!=prefix:
        return None
    return pairs[len(prefix):],middle


def transport_paths(phase, head=False):
    """Enumerate the entire selected prefix relation, including both end carries."""
    from .stationary_plateau_buffers import transitions
    prefix=HEADS if head else PADDING
    roots=((0,0,1,0,0),(0,0,1,1,1)) if head else (
        (phase,0,0,0,12 if phase==0 else 0),STATES[phase])
    paths=[(root,(root,)) for root in roots]
    for source,target in zip(prefix[phase],prefix[1-phase]):
        paths=[(q,path+(q,)) for old,path in paths
               for output,q in transitions(BASE,old,source) if output==target]
    return sorted(path for _,path in paths)


def decode(code, width):
    pairs=[]
    for _ in range(width//2):
        code,s=divmod(code,51)
        pairs.append(s)
    return realize(pairs,code if width%2 else None)


def finite_controls(maximum_width=4, cap=256):
    """Complete radial controls at the declared widths, with every failure time."""
    records=[]
    for phase in (0,1):
        for width in range(maximum_width+1):
            counts={};survivors=0;returns=[];branch_zero_witness=None
            total=51**(width//2)*26**(width%2)
            for code in range(total):
                initial=decode(code,width);current=initial
                for elapsed in range(cap):
                    next_state=step(*current,(phase+elapsed)%2)
                    if next_state is None:
                        counts[elapsed]=counts.get(elapsed,0)+1
                        break
                    if branch_zero_witness is None and step(*current,(phase+elapsed)%2,True) is None:
                        branch_zero_witness={'code':code,'elapsed':elapsed,
                                            'source':current,'target':next_state}
                    current=next_state
                    if (elapsed+1)%22==0:
                        k=(elapsed+1)//22
                        p,m=radial(*current)
                        if p[:11*k]==PADDING[phase]*k:
                            returns.append({'code':code,'blocks':k,'target_radial':(p[11*k:],m)})
                else:survivors+=1
            records.append({'phase':phase,'width':width,'sources':total,'cap':cap,
                            'failure_histogram':sorted(counts.items()),'cap_survivors':survivors,
                            'return_edges':returns,'first_zero_branch_witness':branch_zero_witness})
    return records


def build_certificate():
    return {'schema':'compatible-center-returns-v1',
            'base':BASE,'states':STATES,'heads':HEADS,'padding':PADDING,
            'head_paths':[transport_paths(p,True) for p in (0,1)],
            'padding_paths':[transport_paths(p) for p in (0,1)],
            'prefix_sums':[sum(s) for s in PADDING],
            'alternating_prefix_sums':[sum((-1)**i*s for i,s in enumerate(w)) for w in PADDING],
            'mod25_return_offsets':[
                [[(c+5*k*(3*c-1))%25 for c in range(25)] for k in range(5)],
                [[(c+15*k*c)%25 for c in range(25)] for k in range(5)]],
            'odd_width_return_target_mod27':[0,12],
            'finite_controls':finite_controls(),
            'both_second_overflow_branches_retained':True,
            'all_width_conditional_head_and_padding_laws':True,
            'one_block_embeds_broad_orbits_and_returns_into_narrow':True,
            'unrestricted_width_broad_narrow_infinite_existence_equivalent':True,
            'mixed_block_cycle_sufficient_for_infinite_auxiliary_orbit':True,
            'all_width_finite_center_existence_asserted':False,
            'ordinary_lychrel_existence_asserted':False,
            'solver_unsat_used_as_proof':False}


def query(width, blocks=1, phase=0, timeout_ms=3000, fixed=True, require_second_overflow=False):
    """Encode all finite centers at one width; arithmetic cannot wrap at 6 bits."""
    if type(width) is not int or width < 0 or type(blocks) is not int or blocks < 1:
        raise ValueError('nonnegative width and positive blocks required')
    if phase not in (0,1) or timeout_ms < 1:
        raise ValueError('invalid phase or timeout')
    lines=[f'(set-option :timeout {timeout_ms})','(set-option :produce-models true)',
           '(set-logic QF_BV)']
    def const(n):return f'(_ bv{n} 6)'
    def add(*terms):
        if len(terms)==1:return terms[0]
        return f'(bvadd {terms[0]} {add(*terms[1:])})'
    def eq(a,b):lines.append(f'(assert (= {a} {b}))')
    def digit(name):
        lines.extend((f'(declare-const {name} (_ BitVec 6))',
                      f'(assert (bvule {name} {const(25)}))'))
        return name
    def carries(name,n,low,high):
        if high is None:
            flag=f'{name}_final'
            lines.append(f'(declare-const {flag} Bool)')
            last=f'(ite {flag} {const(1)} {const(0)})'
            scaled=f'(ite {flag} {const(26)} {const(0)})'
        else:
            last,scaled=const(high),const(26*high)
        if n==0:
            eq(const(low),last)
            return [const(low)], [const(26*low)]
        flags=[f'{name}_{i}' for i in range(1,n)]
        lines.extend(f'(declare-const {v} Bool)' for v in flags)
        return ([const(low)]+[f'(ite {v} {const(1)} {const(0)})' for v in flags]+[last],
                [const(26*low)]+[f'(ite {v} {const(26)} {const(0)})' for v in flags]+[scaled])
    center=[digit(f'x_{i}') for i in range(width)]
    for i in range(width//2):
        lines.append(f'(assert (or (= {center[-1-i]} {const(0)}) (= {center[i]} {const(25)})))')
    word=list(center)
    for elapsed in range(22*blocks):
        a,d,e,f,k=STATES[(phase+elapsed)%2]
        n=len(word)
        first=[digit(f'h_{elapsed}_{i}') for i in range(n)]
        c,C=carries(f'c_{elapsed}',n,a,d)
        for i in range(n):eq(add(word[i],word[-1-i],c[i]),add(first[i],C[i+1]))
        c,C=carries(f'e_{elapsed}',n,e,f if require_second_overflow else None)
        following=[digit(f'y_{elapsed}_{i}') for i in range(n)]+[add(const(k-f),c[-1])]
        for i in range(n):eq(add(first[i],first[-1-i],c[i]),add(following[i],C[i+1]))
        word=following
    prefix=PADDING[phase]*blocks
    for i,s in enumerate(prefix):eq(add(word[i],word[-1-i]),const(s))
    cut=len(prefix)
    if fixed:
        for i in range(width//2):eq(add(word[cut+i],word[-cut-1-i]),add(center[i],center[-1-i]))
        if width%2:eq(word[cut+width//2],center[width//2])
    smt='\n'.join(lines)+'\n(check-sat)\n'
    return {'base':BASE,'width':width,'blocks':blocks,'phase':phase,'fixed_center':fixed,
            'require_second_overflow':require_second_overflow,
            'successful_maps_required':22*blocks,'timeout_ms':timeout_ms,'bit_width':6,
            'query_digest':sha256(smt.encode()).hexdigest(),'query_bytes':len(smt.encode()),
            'smt2':smt,'variables':center}


def solve(problem):
    path=ctypes.util.find_library('z3')
    if path is None:raise RuntimeError('optional system libz3 is unavailable')
    lib=ctypes.CDLL(path);ptr=ctypes.c_void_p
    lib.Z3_mk_config.restype=ptr
    lib.Z3_mk_context.argtypes=[ptr];lib.Z3_mk_context.restype=ptr
    lib.Z3_del_config.argtypes=[ptr];lib.Z3_del_context.argtypes=[ptr]
    lib.Z3_eval_smtlib2_string.argtypes=[ptr,ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    lib.Z3_get_full_version.restype=ctypes.c_char_p
    config=lib.Z3_mk_config();context=lib.Z3_mk_context(config);lib.Z3_del_config(config)
    started=time.monotonic()
    try:
        status=lib.Z3_eval_smtlib2_string(context,problem['smt2'].encode()).decode().strip()
        if status not in ('sat','unsat','unknown'):raise RuntimeError(status)
        result={k:v for k,v in problem.items() if k not in ('smt2','variables')}
        result.update(status=status,elapsed_seconds=time.monotonic()-started,
                      solver_library=path,solver_version=lib.Z3_get_full_version().decode(),
                      unsat_independently_certified=False,sat_model_replayed=False)
        if status=='sat':
            variables=problem['variables']
            model=lib.Z3_eval_smtlib2_string(context,('(get-value ('+' '.join(variables)+'))').encode()).decode() if variables else ''
            values={name:int(value,2 if kind=='b' else 16)
                    for name,kind,value in re.findall(r'\((x_\d+) #([bx])([0-9a-f]+)\)',model)}
            if set(values)!=set(variables):raise ValueError('incomplete center model')
            digits=[values[v] for v in variables]
            value=sum(d*BASE**i for i,d in enumerate(digits))
            target=return_target(value,problem['width'],problem['blocks'],problem['phase'],problem['require_second_overflow'])
            assert target is not None
            assert not problem['fixed_center'] or target==radial(value,problem['width'])
            result.update(center_digits_least_first=digits,target_radial=target,sat_model_replayed=True)
        return result
    finally:lib.Z3_del_context(context)
