"""Exact bounded-width raw plateau completion constraints.

The optional search backend uses the system Z3 shared library through ctypes.
Finite witnesses can be validated with ordinary integer arithmetic and do not
require Z3, the folded image recognizers, or an unbounded completion search.
"""

import ctypes
import ctypes.util
import re
import time


def completion_problem(base, predecessor_depth, input_width, *,
                       decision_depth=3, drive=None, fixed_digits=(),
                       timeout_ms=3000):
    """Build exact QF_BV digit/carry equations for a raw predecessor chain.

All words retain their stated widths, including leading zeros. fixed_digits
contains (least-first final-word index, digit) pairs; negative indices follow
Python indexing. The final word has compressed endpoints (base-4, 1).
"""
    integers = (base, predecessor_depth, input_width, decision_depth, timeout_ms)
    if any(type(value) is not int for value in integers):
        raise TypeError("integer parameters required")
    if (base < 6 or base % 2 or predecessor_depth < 1 or input_width < 2
            or decision_depth < 1 or timeout_ms < 1):
        raise ValueError("even base >=6, positive depths/time, and input width >=2 required")
    output_width = input_width + predecessor_depth
    if 2 * decision_depth >= output_width - 1:
        raise ValueError("the requested decisive pair must precede the compressed center")
    if drive is not None and (type(drive) is not int or drive not in (0, 1)):
        raise ValueError("drive must be None, zero, or one")
    bits = (2 * base).bit_length()
    statements = [f"(set-option :timeout {timeout_ms})",
                  "(set-option :produce-models true)", "(set-logic QF_BV)"]

    def numeral(value):
        return f"(_ bv{value} {bits})"

    def variable(name, maximum):
        statements.extend((f"(declare-const {name} (_ BitVec {bits}))",
                           f"(assert (bvule {name} {numeral(maximum)}))"))
        return name

    def equal(left, right):
        statements.append(f"(assert (= {left} {right}))")

    def add(*terms):
        expression = terms[0]
        for term in terms[1:]:
            expression = f"(bvadd {expression} {term})"
        return expression

    def base_times(carry):
        return f"(bvmul {numeral(base)} {carry})"

    words = [[variable(f"v_{phase}_{i}", base - 1)
              for i in range(input_width - 1 + phase)]
             for phase in range(predecessor_depth + 1)]
    for phase in range(predecessor_depth):
        width = len(words[phase])
        middle = [variable(f"h_{phase}_{i}", base - 1) for i in range(width)]
        first = ([numeral(1)]
                 + [variable(f"a_{phase}_{i}", 1) for i in range(1, width)]
                 + [numeral(0)])
        second = ([numeral(0)]
                  + [variable(f"c_{phase}_{i}", 1) for i in range(1, width + 1)])
        for i in range(width):
            equal(add(middle[i], base_times(first[i + 1])),
                  add(words[phase][i], words[phase][-1 - i], first[i]))
            equal(add(words[phase + 1][i], base_times(second[i + 1])),
                  add(middle[i], middle[-1 - i], second[i]))
        equal(words[phase + 1][-1], second[-1])
    equal(words[-1][-1], numeral(1))
    equal(words[-1][0], numeral(base - 4))
    for i in range(1, decision_depth):
        equal(add(words[-1][i], words[-1][-1 - i]), numeral(base - 1))
    decisive = add(words[-1][decision_depth], words[-1][-1 - decision_depth])
    if drive is None:
        statements.append(f"(assert (not (= {decisive} {numeral(base - 1)})))")
    else:
        comparison = "bvugt" if drive else "bvult"
        statements.append(f"(assert ({comparison} {decisive} {numeral(base - 1)}))")
    for index, digit in fixed_digits:
        if type(index) is not int or type(digit) is not int or not 0 <= digit < base:
            raise ValueError("fixed digits must have integer indices and valid digits")
        normalized = index if index >= 0 else output_width + index
        if not 0 <= normalized < output_width:
            raise ValueError("fixed digit index out of range")
        if normalized == 0:
            if digit != 1:
                statements.append("(assert false)")
        else:
            equal(words[-1][normalized - 1], numeral(digit))
    return {"smt2": "\n".join(statements) + "\n(check-sat)\n",
            "variables": words, "bit_width": bits,
            "base": base, "raw_predecessor_depth": predecessor_depth,
            "input_width": input_width, "output_width": output_width,
            "decision_depth": decision_depth, "drive_requested": drive,
            "fixed_final_digits": [list(pair) for pair in fixed_digits],
            "solver_timeout_ms": timeout_ms}


def solve_problem(problem):
    """Solve one finite formula; callers should also enforce a process cap."""
    library_path = ctypes.util.find_library("z3")
    if library_path is None:
        raise RuntimeError("optional system Z3 shared library is unavailable")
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
        status = library.Z3_eval_smtlib2_string(
            context, problem["smt2"].encode()).decode().strip()
        result = {key: value for key, value in problem.items()
                  if key not in ("smt2", "variables")}
        result.update(status=status, elapsed_seconds=time.monotonic() - started,
                      solver_library=library_path,
                      solver_version=library.Z3_get_full_version().decode())
        if status == "sat":
            names = [name for row in problem["variables"] for name in row]
            query = "(get-value (" + " ".join(names) + "))"
            model = library.Z3_eval_smtlib2_string(context, query.encode()).decode()
            values = {name: int(value, 2 if kind == "b" else 16)
                      for name, kind, value in re.findall(
                          r"\((v_\d+_\d+) #([bx])([0-9a-f]+)\)", model)}
            if set(values) != set(names):
                raise ValueError("incomplete or unsupported Z3 bit-vector model")
            result["chain_least_first"] = [[1] + [values[name] for name in row]
                                          for row in problem["variables"]]
        elif status not in ("unsat", "unknown"):
            raise RuntimeError(f"unexpected solver response: {status}")
        return result
    finally:
        library.Z3_del_context(context)
