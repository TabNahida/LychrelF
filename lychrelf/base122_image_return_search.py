"""Bounded exact return queries with constructive residual image witnesses.

Every queried vertex has a literal preimage for U(C). Solver UNSAT is a
diagnostic only; SAT requires arbitrary-precision integer replay.
"""
import ctypes
import ctypes.util
from hashlib import sha256
import re
import time

from .base122_center_images import accepts, radial, step, twisted

BASE = 122


def modulus_for_cycle(total_half_blocks):
    if total_half_blocks % 10:
        return 121
    if total_half_blocks % 110:
        return 11
    return None


def query(width, half_blocks=(1,), cycle=True, timeout_ms=10000,
          residue_filters=True, pinned_radials=None, forbid_initial_half_prefix=False):
    """Query a directed path or cycle at one retained width, with all vertices in L."""
    if type(width) is not int or width < 0:
        raise ValueError('nonnegative integral width required')
    half_blocks = tuple(half_blocks)
    if not half_blocks or any(type(k) is not int or k < 1 for k in half_blocks):
        raise ValueError('positive integral half-block counts required')
    vertex_count = len(half_blocks) if cycle else len(half_blocks)+1
    lines = [f'(set-option :timeout {timeout_ms})',
             '(set-option :produce-models true)', '(set-logic QF_BV)']
    def c(v, size=8): return f'(_ bv{v} {size})'
    def add(*xs):
        if not xs: return c(0)
        if len(xs) == 1: return xs[0]
        return f'(bvadd {xs[0]} {add(*xs[1:])})'
    def sub(x, y): return f'(bvsub {x} {y})'
    def eq(x, y): lines.append(f'(assert (= {x} {y}))')
    def digit(name):
        lines.append(f'(declare-const {name} (_ BitVec 8))')
        lines.append(f'(assert (bvule {name} {c(121)}))')
        return name
    def source(label, n):
        result = [digit(f'{label}_{i}') for i in range(n)]
        for i in range(n//2):
            lines.append(f'(assert (or (= {result[i]} {c(121)}) '
                         f'(= {result[-1-i]} {c(0)})))')
        return result
    def carries(label, n, initial, final=None):
        flags = [f'{label}_{i}' for i in range(1, n+1)]
        lines.extend(f'(declare-const {v} Bool)' for v in flags)
        values = [c(initial)]+[f'(ite {v} {c(1)} {c(0)})' for v in flags]
        scaled = [c(122*initial)]+[f'(ite {v} {c(122)} {c(0)})' for v in flags]
        if final is not None: eq(values[-1], c(final))
        return values, scaled
    def transform(word, label):
        n = len(word)
        h = [digit(f'{label}_h_{i}') for i in range(n)]
        a, A = carries(label+'_a', n, 1, 1)
        for i in range(n): eq(add(word[i], word[-1-i], a[i]), add(h[i], A[i+1]))
        b, B = carries(label+'_b', n, 0)
        following = [digit(f'{label}_y_{i}') for i in range(n)]+[sub(c(112), b[-1])]
        for i in range(n):
            eq(add(h[i], h[-1-i], b[i]), add(sub(c(121), following[i]), B[i+1]))
        return following
    def target(word, vertex, k):
        prefix = tuple(s for i in range(k) for s in
                       ((199, 109, 129, 116) if i % 2 == 0 else (43, 133, 113, 126)))
        for i, s in enumerate(prefix): eq(add(word[i], word[-1-i]), c(s))
        cut = len(prefix)
        for i in range(width//2):
            pair = add(vertex[i], vertex[-1-i])
            eq(add(word[cut+i], word[-cut-1-i]), sub(c(242), pair) if k % 2 else pair)
        if width % 2:
            middle = vertex[width//2]
            eq(word[cut+width//2], sub(c(121), middle) if k % 2 else middle)
    vertices = [source(f'v{j}', width) for j in range(vertex_count)]
    if forbid_initial_half_prefix:
        if width < 8: raise ValueError('prefix exclusion requires width at least eight')
        clauses = [f'(not (= {add(vertices[0][i], vertices[0][-1-i])} {c(s)}))'
                   for i, s in enumerate((199, 109, 129, 116))]
        lines.append('(assert (or '+' '.join(clauses)+'))')
    preimages = [source(f'p{j}', width+7) for j in range(vertex_count)]
    for j, (vertex, preimage) in enumerate(zip(vertices, preimages)):
        target(transform(preimage, f'image{j}'), vertex, 1)
    for j, k in enumerate(half_blocks):
        word = vertices[j]
        for t in range(8*k): word = transform(word, f'e{j}t{t}')
        target(word, vertices[(j+1) % vertex_count], k)
    if residue_filters and cycle:
        modulus = modulus_for_cycle(sum(half_blocks))
        for vertex in vertices:
            if modulus:
                size = max(8, (121*width+1).bit_length())
                total = c(0, size)
                for x in vertex: total = f'(bvadd {total} ((_ zero_extend {size-8}) {x}))'
                eq(f'(bvurem {total} {c(modulus, size)})', c(95 % modulus, size))
            if width % 2:
                size = max(9, (123*(width+1)+1).bit_length())
                total = c(0, size)
                for i, x in enumerate(vertex):
                    term = f'((_ zero_extend {size-8}) {x})'
                    if i % 2: term = f'(bvsub {c(123, size)} {term})'
                    total = f'(bvadd {total} {term})'
                eq(f'(bvurem {total} {c(123, size)})', c(112, size))
    if pinned_radials:
        for j, (pairs, middle) in pinned_radials.items():
            if not 0 <= j < vertex_count or 2*len(pairs)+(middle is not None) != width:
                raise ValueError('invalid pin')
            for i, s in enumerate(pairs): eq(add(vertices[j][i], vertices[j][-1-i]), c(s))
            if middle is not None: eq(vertices[j][width//2], c(middle))
    smt2 = '\n'.join(lines)+'\n(check-sat)\n'
    return {'schema': 'base122-image-return-query-v1', 'width': width,
            'half_blocks': half_blocks, 'cycle': cycle, 'vertex_count': vertex_count,
            'timeout_ms': timeout_ms, 'residue_filters': residue_filters,
            'cycle_modulus': modulus_for_cycle(sum(half_blocks)) if cycle and residue_filters else None,
            'all_vertices_require_literal_U_preimages': True,
            'forbid_initial_half_prefix': forbid_initial_half_prefix,
            'pinned_radials': pinned_radials or {},
            'query_sha256': sha256(smt2.encode()).hexdigest(), 'query_bytes': len(smt2.encode()),
            'smt2': smt2, 'vertex_variables': vertices, 'preimage_variables': preimages}


def replay(width, half_blocks, cycle, vertices, preimages):
    count = len(half_blocks) if cycle else len(half_blocks)+1
    if len(vertices) != count or len(preimages) != count:
        raise ValueError('incomplete model')
    vertex_records = []
    for center, preimage in zip(vertices, preimages):
        if not 0 <= center < BASE**width or not 0 <= preimage < BASE**(width+7):
            raise ValueError('out-of-range model')
        pairs, middle = radial(center, width)
        if not accepts(pairs, middle): raise ValueError('vertex outside residual image language')
        image = step(preimage, width+7)
        if image is None or radial(*image) != twisted(pairs, middle):
            raise ValueError('invalid literal image witness')
        vertex_records.append({'center': center, 'width': width, 'radial': (pairs, middle),
                               'preimage': preimage, 'preimage_width': width+7,
                               'preimage_output': image})
    edges = []
    for j, k in enumerate(half_blocks):
        current = vertices[j], width
        orbit = [current]
        for _ in range(8*k):
            current = step(*current)
            if current is None: raise ValueError('edge terminates before required return')
            orbit.append(current)
        destination = (j+1) % count
        if radial(*current) != twisted(*radial(vertices[destination], width), k):
            raise ValueError('incorrect return target')
        edges.append({'source_vertex': j, 'target_vertex': destination,
                      'half_blocks': k, 'literal_orbit': orbit})
    return {'vertices': vertex_records, 'edges': edges,
            'is_cycle': cycle, 'all_vertices_in_L': True, 'literal_replay_passed': True}


def solve(problem, library_path=None):
    path = library_path or ctypes.util.find_library('z3')
    if not path: raise RuntimeError('optional libz3 unavailable')
    lib = ctypes.CDLL(path); ptr = ctypes.c_void_p
    lib.Z3_mk_config.restype = ptr
    lib.Z3_mk_context.argtypes = [ptr]; lib.Z3_mk_context.restype = ptr
    lib.Z3_del_config.argtypes = [ptr]; lib.Z3_del_context.argtypes = [ptr]
    lib.Z3_eval_smtlib2_string.argtypes = [ptr, ctypes.c_char_p]
    lib.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
    lib.Z3_get_full_version.restype = ctypes.c_char_p
    config = lib.Z3_mk_config(); context = lib.Z3_mk_context(config); lib.Z3_del_config(config)
    started = time.monotonic()
    try:
        status = lib.Z3_eval_smtlib2_string(context, problem['smt2'].encode()).decode().strip()
        if status not in ('sat', 'unsat', 'unknown'): raise RuntimeError(status)
        result = {k: v for k, v in problem.items() if k not in
                  ('smt2', 'vertex_variables', 'preimage_variables')}
        result.update(status=status, elapsed_seconds=time.monotonic()-started,
                      solver_library=path, solver_version=lib.Z3_get_full_version().decode(),
                      solver_unsat_used_as_proof=False, unsat_independently_certified=False)
        if status == 'sat':
            groups = problem['vertex_variables']+problem['preimage_variables']
            variables = sum(groups, [])
            model = lib.Z3_eval_smtlib2_string(context,
                ('(get-value ('+' '.join(variables)+'))').encode()).decode()
            values = {name: int(value, 2 if kind == 'b' else 16) for name, kind, value in
                      re.findall(r'\(([vp]\d+_\d+) #([bx])([0-9a-f]+)\)', model)}
            if set(values) != set(variables): raise ValueError('incomplete model extraction')
            numbers = [sum(values[x]*BASE**i for i, x in enumerate(group)) for group in groups]
            n = problem['vertex_count']
            result['witness'] = replay(problem['width'], problem['half_blocks'], problem['cycle'],
                                       numbers[:n], numbers[n:])
        return result
    finally:
        lib.Z3_del_context(context)
