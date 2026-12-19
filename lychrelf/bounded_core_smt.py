"""Exact finite digit/carry constraints for variable-base returning cores.

The analytic base bound supplies finite coverage at each width. Solver SAT
models still require independent integer verification; timeouts and UNSAT
responses are recorded separately from independently checked certificates.
"""

import ctypes
import ctypes.util
import re
import time

from .core_base_bounds import strict_core_base_bound


def core_problem(width, *, minimum_base=2, maximum_base=None, excluded_bases=(),
                 fixed_base=None, arithmetic="integer", timeout_ms=10000):
    """Encode both raw/ordinary pairs, retaining every fixed-width zero."""
    if type(width) is not int or width < 1:
        raise ValueError("a positive integer width is required")
    if type(minimum_base) is not int or minimum_base < 2:
        raise ValueError("minimum_base must be an integer at least two")
    bound = strict_core_base_bound(width)
    if maximum_base is None:
        maximum_base = bound-1
    if type(maximum_base) is not int or not minimum_base <= maximum_base < bound:
        raise ValueError("maximum_base must lie below the strict analytic bound")
    if fixed_base is not None and (type(fixed_base) is not int or not minimum_base <= fixed_base <= maximum_base):
        raise ValueError("fixed_base must lie in the requested interval")
    if arithmetic not in ("integer", "bitvector"):
        raise ValueError("arithmetic must be integer or bitvector")
    if type(timeout_ms) is not int or timeout_ms < 1:
        raise ValueError("positive integer timeout required")
    if any(type(base) is not int or base < 2 for base in excluded_bases):
        raise ValueError("excluded bases must be integers at least two")
    bits = bound.bit_length()+2
    bv = arithmetic == "bitvector"
    lines = [f"(set-option :timeout {timeout_ms})", "(set-option :produce-models true)",
             "(set-logic QF_BV)" if bv else "(set-logic QF_LIA)"]

    def constant(value):
        return f"(_ bv{value} {bits})" if bv else str(value)

    def add(*terms):
        value = terms[0]
        for term in terms[1:]:
            value = f"({'bvadd' if bv else '+'} {value} {term})"
        return value

    def equal(left, right):
        lines.append(f"(assert (= {left} {right}))")

    def lower(left, right, *, strict=False):
        operation = ("bvult" if strict else "bvule") if bv else ("<" if strict else "<=")
        lines.append(f"(assert ({operation} {left} {right}))")

    def variable(name, digit=False):
        lines.append(f"(declare-const {name} {'(_ BitVec '+str(bits)+')' if bv else 'Int'})")
        if digit:
            lower(constant(0), name)
            lower(name, "base", strict=True)
        return name

    zero, one = constant(0), constant(1)
    variable("base")
    lower(constant(minimum_base), "base")
    lower("base", constant(maximum_base))
    equal(f"({'bvurem' if bv else 'mod'} base {constant(4)})", constant(2))
    if fixed_base is not None:
        equal("base", constant(fixed_base))
    for base in sorted(set(excluded_bases)):
        if minimum_base <= base <= maximum_base:
            lines.append(f"(assert (not (= base {constant(base)})))")
    maximum_digit = f"({'bvsub' if bv else '-'} base {one})"
    lengths = (width, width+1, width+1, width+2)
    words = [[variable(f"d_{phase}_{i}", True) for i in range(n)]
             for phase, n in enumerate(lengths)]
    final = [zero]+words[0]+[maximum_digit]

    def carry_vector(label, length, initial):
        names = [None]
        for i in range(1, length):
            name = f"c_{label}_{i}"
            lines.append(f"(declare-const {name} Bool)")
            names.append(name)
        return [one if initial else zero]+[f"(ite {name} {one} {zero})" for name in names[1:]]+[zero], \
            [zero]+[f"(ite {name} base {zero})" for name in names[1:]]+[zero]

    for phase, source in enumerate(words):
        target = words[phase+1] if phase < 3 else final
        n = len(source)
        raw = phase % 2 == 0
        carry, scaled = carry_vector(phase, n+int(raw), not raw)
        if raw:
            equal(add(source[0], "base"), add(target[0], scaled[1], one))
            for i in range(1, n):
                equal(add(source[i], source[n-i], carry[i]), add(target[i], scaled[i+1]))
            equal(add(source[0], carry[n]), add(target[n], one))
        else:
            for i in range(n):
                equal(add(source[i], source[n-1-i], carry[i]), add(target[i], scaled[i+1]))
    return {"width": width, "minimum_base": minimum_base, "maximum_base": maximum_base,
            "strict_analytic_base_bound": bound, "fixed_base": fixed_base,
            "excluded_bases": sorted(set(excluded_bases)), "arithmetic": arithmetic,
            "bit_width": bits if bv else None, "timeout_ms": timeout_ms,
            "variables": ["base"]+[v for word in words for v in word], "words": words,
            "smt2": "\n".join(lines)+"\n(check-sat)\n"}


def solve(problem):
    """Optional libz3 backend. The caller must impose a process time limit."""
    library_path = ctypes.util.find_library("z3")
    if library_path is None:
        raise RuntimeError("system libz3 was not found")
    library = ctypes.CDLL(library_path)
    pointer = ctypes.c_void_p
    library.Z3_mk_config.restype = pointer
    library.Z3_mk_context.argtypes = [pointer]
    library.Z3_mk_context.restype = pointer
    library.Z3_del_config.argtypes = [pointer]
    library.Z3_del_context.argtypes = [pointer]
    library.Z3_eval_smtlib2_string.argtypes = [pointer, ctypes.c_char_p]
    library.Z3_eval_smtlib2_string.restype = ctypes.c_char_p
    library.Z3_get_full_version.restype = ctypes.c_char_p
    config = library.Z3_mk_config()
    context = library.Z3_mk_context(config)
    library.Z3_del_config(config)
    started = time.monotonic()
    try:
        status = library.Z3_eval_smtlib2_string(context, problem["smt2"].encode()).decode().strip()
        result = {k: v for k, v in problem.items() if k not in ("smt2", "variables", "words")}
        result.update(status=status, elapsed_seconds=time.monotonic()-started,
                      solver_library=library_path, solver_version=library.Z3_get_full_version().decode())
        if status == "sat":
            query = "(get-value ("+" ".join(problem["variables"])+"))"
            model = library.Z3_eval_smtlib2_string(context, query.encode()).decode()
            if problem["arithmetic"] == "integer":
                values = {name: int(value) for name, value in re.findall(r"\((\w+) (\d+)\)", model)}
            else:
                values = {name: int(value, 2 if kind == "b" else 16)
                          for name, kind, value in re.findall(r"\((\w+) #([bx])([0-9a-f]+)\)", model)}
            if set(values) != set(problem["variables"]):
                raise ValueError("incomplete or unsupported solver model")
            result["base"] = values["base"]
            result["words_least_first"] = [[values[v] for v in word] for word in problem["words"]]
        elif status not in ("unknown", "unsat"):
            raise RuntimeError(f"unexpected solver response: {status}")
        return result
    finally:
        library.Z3_del_context(context)
