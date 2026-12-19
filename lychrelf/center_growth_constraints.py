"""Bounded carry constraints for growth returns; solver answers are diagnostic."""
import ctypes
import ctypes.util
from hashlib import sha256
import re
import time
from .temporal_plateau_buffers import PATTERNS


def problem(family, width, timeout_ms=5000):
    if family not in ('senary', 'nineteen'):
        raise ValueError('family must be senary or nineteen')
    if type(width) is not int or width < 0:
        raise ValueError('a nonnegative integer center width is required')
    if type(timeout_ms) is not int or timeout_ms < 1:
        raise ValueError('a positive integer timeout is required')
    base, bits, steps, blocks = (6,4,48,2) if family=='senary' else (19,6,18,3)
    pattern = list(PATTERNS[0]) if family=='senary' else [16,23,9]
    lines=[f'(set-option :timeout {timeout_ms})', '(set-option :produce-models true)', '(set-logic QF_BV)']
    def constant(value): return f'(_ bv{value} {bits})'
    def digit(name):
        lines.extend([f'(declare-const {name} (_ BitVec {bits}))',
                      f'(assert (bvule {name} {constant(base-1)}))'])
        return name
    def bit(name):
        lines.append(f'(declare-const {name} Bool)')
        return name
    def carry(name, scale=1): return f'(ite {name} {constant(scale)} {constant(0)})'
    def add(*terms): return terms[0] if len(terms)==1 else f'(bvadd {terms[0]} {add(*terms[1:])})'
    def equal(left,right): lines.append(f'(assert (= {left} {right}))')
    center=[digit(f'x_{i}') for i in range(width)]
    for i in range(width//2):
        lines.append(f'(assert (or (= {center[-i-1]} {constant(0)}) (= {center[i]} {constant(base-1)})))')
    word=list(center)
    if family=='senary':
        word=[constant(min(s,base-1)) for s in pattern]+word+[
            constant(max(s-base+1,0)) for s in reversed(pattern)]
    for step in range(steps):
        n=len(word)
        first=[digit(f'z_{step}_{i}') for i in range(n)]
        initial='true' if family=='senary' else 'false'
        c=[initial]+[bit(f'c_{step}_{i}') for i in range(1,n)]+['false']
        for i in range(n):
            equal(add(word[i],word[-1-i],carry(c[i])),add(first[i],carry(c[i+1],base)))
        d=['false' if family=='senary' else 'true']+[
            bit(f'e_{step}_{i}') for i in range(1,n+1)]
        following=[digit(f'y_{step}_{i}') for i in range(n)]+[carry(d[-1])]
        for i in range(n):
            equal(add(first[i],first[-1-i],carry(d[i])),add(following[i],carry(d[i+1],base)))
        word=following
    target=pattern*blocks
    for i,symbol in enumerate(target):
        equal(add(word[i],word[-1-i]),constant(symbol))
    cut=len(target)
    for i in range(width//2):
        equal(add(word[cut+i],word[-cut-1-i]),add(center[i],center[-1-i]))
    if width%2:
        equal(word[cut+width//2],center[width//2])
    source='\n'.join(lines)+'\n(check-sat)\n'
    return {'family':family,'center_width':width,'timeout_ms':timeout_ms,
            'base':base,'bit_width':bits,'successful_maps_required':steps,
            'output_prefix_blocks':blocks,'phase':0,
            'query_digest_algorithm':'sha256','query_digest':sha256(source.encode()).hexdigest(),
            'query_bytes':len(source.encode()),'smt2':source,'variables':center}


def reverse(value,width,base):
    result=0
    for _ in range(width):
        value,digit=divmod(value,base)
        result=base*result+digit
    assert value==0
    return result


def replay_model(family,center):
    """Validate any SAT claim by literal integers, independently of bit equations."""
    base=6 if family=='senary' else 19
    assert all(type(d) is int and 0<=d<base for d in center)
    pattern=list(PATTERNS[0]) if family=='senary' else [16,23,9]
    word=list(center)
    if family=='senary':
        word=[min(s,base-1) for s in pattern]+word+[max(s-base+1,0) for s in reversed(pattern)]
    width=len(word);value=sum(d*base**i for i,d in enumerate(word))
    for _ in range(48 if family=='senary' else 18):
        first=value+reverse(value,width,base)+int(family=='senary')
        if first>=base**width:
            return False
        value=first+reverse(first,width,base)+int(family=='nineteen')
        width+=1
    output=[]
    for _ in range(width):
        value,digit=divmod(value,base)
        output.append(digit)
    target=pattern*(2 if family=='senary' else 3)
    if [output[i]+output[-1-i] for i in range(len(target))]!=target:
        return False
    inner=output[len(target):-len(target)]
    return len(inner)==len(center) and all(inner[i]+inner[-1-i]==center[i]+center[-1-i]
                                           for i in range((len(center)+1)//2))


def solve(query):
    path=ctypes.util.find_library('z3')
    if path is None:
        raise RuntimeError('optional system libz3 is unavailable')
    library=ctypes.CDLL(path);pointer=ctypes.c_void_p
    library.Z3_mk_config.restype=pointer
    library.Z3_mk_context.argtypes=[pointer];library.Z3_mk_context.restype=pointer
    library.Z3_del_config.argtypes=[pointer];library.Z3_del_context.argtypes=[pointer]
    library.Z3_eval_smtlib2_string.argtypes=[pointer,ctypes.c_char_p]
    library.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    library.Z3_get_full_version.restype=ctypes.c_char_p
    configuration=library.Z3_mk_config();context=library.Z3_mk_context(configuration)
    library.Z3_del_config(configuration)
    start=time.monotonic()
    try:
        status=library.Z3_eval_smtlib2_string(context,query['smt2'].encode()).decode().strip()
        if status not in ('sat','unsat','unknown'):
            raise RuntimeError(f'unexpected solver response: {status}')
        result={key:value for key,value in query.items() if key not in ('smt2','variables')}
        result.update(status=status,elapsed_seconds=time.monotonic()-start,
                      solver_library=path,solver_version=library.Z3_get_full_version().decode(),
                      unsat_independently_certified=False,sat_model_replayed=False)
        if status=='sat':
            values={}
            if query['variables']:
                request='(get-value ('+' '.join(query['variables'])+'))'
                model=library.Z3_eval_smtlib2_string(context,request.encode()).decode()
                values={name:int(value,2 if kind=='b' else 16)
                        for name,kind,value in re.findall(r'\((x_\d+) #([bx])([0-9a-f]+)\)',model)}
            if set(values)!=set(query['variables']):
                raise ValueError('incomplete solver center model')
            center=[values[name] for name in query['variables']]
            assert replay_model(query['family'],center), 'SAT model failed literal replay'
            result.update(center_digits_least_first=center,sat_model_replayed=True)
        return result
    finally:
        library.Z3_del_context(context)
