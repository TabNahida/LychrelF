"""Exact finite base-122 broad-center returns and bounded solver diagnostics."""
import ctypes
import ctypes.util
from hashlib import sha256
import re
import time

BASE=122
PADDING=(199,109,129,116,43,133,113,126)


def reverse(value,width):
    answer=0
    for _ in range(width):
        value,digit=divmod(value,BASE);answer=BASE*answer+digit
    if value:raise ValueError('value exceeds retained width')
    return answer


def step(value,width):
    if width<0 or not 0<=value<BASE**width:raise ValueError('invalid center')
    M=BASE**width;h=value+reverse(value,width)+1-M
    if not 0<=h<M:return None
    return 113*M-1-h-reverse(h,width),width+1


def radial(value,width):
    digits=[]
    for _ in range(width):value,d=divmod(value,BASE);digits.append(d)
    if value:raise ValueError('value exceeds retained width')
    return tuple(digits[i]+digits[-1-i] for i in range(width//2)),digits[width//2] if width%2 else None


def return_target(value,width,blocks=1,half_blocks=False):
    current=value,width
    for _ in range((8 if half_blocks else 16)*blocks):
        current=step(*current)
        if current is None:return None
    pairs,middle=radial(*current);cut=(4 if half_blocks else 8)*blocks
    prefix=(PADDING*(blocks//2)+PADDING[:4]*(blocks%2)) if half_blocks else PADDING*blocks
    if pairs[:cut]!=prefix:return None
    residual=(pairs[cut:],middle)
    if half_blocks and blocks%2:
        residual=tuple(242-s for s in residual[0]),None if middle is None else 121-middle
    return residual


def query(width,blocks=1,timeout_ms=10000,fixed=True,residues=True,arithmetic='bitvector',half_blocks=False):
    """All literal digits and carry boundaries are constrained, including width zero."""
    if type(width) is not int or width<0 or type(blocks) is not int or blocks<1:raise ValueError('invalid width or blocks')
    if arithmetic not in ('bitvector','integer'):raise ValueError('invalid arithmetic')
    bv=arithmetic=='bitvector';bits=8
    lines=[f'(set-option :timeout {timeout_ms})','(set-option :produce-models true)',
           '(set-logic QF_BV)' if bv else '(set-logic QF_LIA)']
    def const(v):return f'(_ bv{v} {bits})' if bv else str(v)
    def add(*xs):
        if not xs:return const(0)
        if len(xs)==1:return xs[0]
        return f"({'bvadd' if bv else '+'} {xs[0]} {add(*xs[1:])})"
    def sub(x,y):return f"({'bvsub' if bv else '-'} {x} {y})"
    def eq(x,y):lines.append(f'(assert (= {x} {y}))')
    def digit(name):
        lines.append(f"(declare-const {name} {'(_ BitVec 8)' if bv else 'Int'})")
        lines.append(f"(assert ({'bvule' if bv else '<='} {name} {const(121)}))")
        if not bv:lines.append(f'(assert (<= 0 {name}))')
        return name
    def carries(label,n,initial,final=None):
        flags=[f'{label}_{i}' for i in range(1,n+1)]
        lines.extend(f'(declare-const {v} Bool)' for v in flags)
        values=[const(initial)]+[f'(ite {v} {const(1)} {const(0)})' for v in flags]
        scaled=[const(122*initial)]+[f'(ite {v} {const(122)} {const(0)})' for v in flags]
        if final is not None:eq(values[-1],const(final))
        return values,scaled
    center=[digit(f'x_{i}') for i in range(width)]
    for i in range(width//2):lines.append(f'(assert (or (= {center[i]} {const(121)}) (= {center[-1-i]} {const(0)})))')
    word=center
    for t in range((8 if half_blocks else 16)*blocks):
        n=len(word);first=[digit(f'h_{t}_{i}') for i in range(n)]
        a,A=carries(f'a_{t}',n,1,1)
        for i in range(n):eq(add(word[i],word[-1-i],a[i]),add(first[i],A[i+1]))
        b,B=carries(f'b_{t}',n,0)
        following=[digit(f'y_{t}_{i}') for i in range(n)]+[sub(const(112),b[-1])]
        for i in range(n):eq(add(first[i],first[-1-i],b[i]),add(sub(const(121),following[i]),B[i+1]))
        word=following
    prefix=(PADDING*(blocks//2)+PADDING[:4]*(blocks%2)) if half_blocks else PADDING*blocks
    for i,s in enumerate(prefix):eq(add(word[i],word[-1-i]),const(s))
    cut=len(prefix);complement=half_blocks and blocks%2
    if fixed:
        for i in range(width//2):
            target=add(center[i],center[-1-i])
            eq(add(word[cut+i],word[-cut-1-i]),sub(const(242),target) if complement else target)
        if width%2:eq(word[cut+width//2],sub(const(121),center[width//2]) if complement else center[width//2])
    # A one-edge self-return is a cycle with total block count blocks.
    if fixed and residues:
        full_blocks=blocks//2 if half_blocks else blocks
        modulus=121 if complement or full_blocks%5 else 11 if full_blocks%55 else None
        if modulus:
            if bv:
                size=max(8,(121*width+1).bit_length())
                terms=[f'((_ zero_extend {size-8}) {x})' for x in center]
                total=f'(_ bv0 {size})'
                for term in terms:total=f'(bvadd {total} {term})'
                lines.append(f'(assert (= (bvurem {total} (_ bv{modulus} {size})) (_ bv{95%modulus} {size})))')
            else:lines.append(f'(assert (= (mod {add(*center)} {modulus}) {95%modulus}))')
        if width%2:
            # At odd width the alternating digit sum is a radial invariant.
            if bv:
                size=max(9,(123*(width+1)+1).bit_length());total=f'(_ bv0 {size})'
                for i,x in enumerate(center):
                    term=f'((_ zero_extend {size-8}) {x})'
                    if i%2:term=f'(bvsub (_ bv123 {size}) {term})'
                    total=f'(bvadd {total} {term})'
                lines.append(f'(assert (= (bvurem {total} (_ bv123 {size})) (_ bv112 {size})))')
            else:
                terms=[x if i%2==0 else f'(- {x})' for i,x in enumerate(center)]
                lines.append(f'(assert (= (mod {add(*terms)} 123) 112))')
    smt='\n'.join(lines)+'\n(check-sat)\n'
    return {'width':width,'blocks':blocks,'fixed_center':fixed,'residue_filters':residues,
            'arithmetic':arithmetic,'timeout_ms':timeout_ms,'half_blocks':half_blocks,
            'successful_maps_required':(8 if half_blocks else 16)*blocks,
            'query_digest':sha256(smt.encode()).hexdigest(),'query_bytes':len(smt.encode()),
            'smt2':smt,'variables':center}


def solve(problem,library_path=None):
    path=library_path or ctypes.util.find_library('z3')
    if not path:raise RuntimeError('optional libz3 is unavailable')
    lib=ctypes.CDLL(path);ptr=ctypes.c_void_p
    lib.Z3_mk_config.restype=ptr;lib.Z3_mk_context.argtypes=[ptr];lib.Z3_mk_context.restype=ptr
    lib.Z3_del_config.argtypes=[ptr];lib.Z3_del_context.argtypes=[ptr]
    lib.Z3_eval_smtlib2_string.argtypes=[ptr,ctypes.c_char_p];lib.Z3_eval_smtlib2_string.restype=ctypes.c_char_p
    lib.Z3_get_full_version.restype=ctypes.c_char_p
    config=lib.Z3_mk_config();context=lib.Z3_mk_context(config);lib.Z3_del_config(config)
    started=time.monotonic()
    try:
        status=lib.Z3_eval_smtlib2_string(context,problem['smt2'].encode()).decode().strip()
        if status not in ('sat','unsat','unknown'):raise RuntimeError(status)
        result={k:v for k,v in problem.items() if k not in ('smt2','variables')}
        result.update(status=status,elapsed_seconds=time.monotonic()-started,solver_library=path,
                      solver_version=lib.Z3_get_full_version().decode(),unsat_independently_certified=False,sat_model_replayed=False)
        if status=='sat':
            variables=problem['variables']
            model=lib.Z3_eval_smtlib2_string(context,('(get-value ('+' '.join(variables)+'))').encode()).decode() if variables else ''
            if problem['arithmetic']=='bitvector':
                values={name:int(value,2 if kind=='b' else 16) for name,kind,value in re.findall(r'\((x_\d+) #([bx])([0-9a-f]+)\)',model)}
            else:values={name:int(value) for name,value in re.findall(r'\((x_\d+) (\d+)\)',model)}
            if set(values)!=set(variables):raise ValueError('incomplete source model')
            digits=[values[v] for v in variables];value=sum(d*BASE**i for i,d in enumerate(digits))
            target=return_target(value,problem['width'],problem['blocks'],problem['half_blocks'])
            assert target is not None
            assert not problem['fixed_center'] or target==radial(value,problem['width'])
            result.update(center_digits_least_first=digits,target_radial=target,sat_model_replayed=True)
        return result
    finally:lib.Z3_del_context(context)
