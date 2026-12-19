"""Finite raw-history controls and exact residue selectors for even bases.

The residue selector identifies an ancestor only when maximal exact history
membership is separately established. It is not a seed reachability test on
arbitrary words. No trajectory beyond a supplied finite cap is generated.
"""

from .raw_plateau_completion import completion_problem


def seed_residue(base, word_width):
    """Residue of compressed F^(word_width-2)(01), on continuation."""
    if type(base) is not int or base < 4 or base % 2:
        raise ValueError("an even integer base at least four is required")
    if type(word_width) is not int or word_width < 2:
        raise ValueError("a fixed word width at least two is required")
    modulus, depth = base - 1, word_width - 2
    # The power is one modulo three. Reducing modulo 3*modulus before
    # the exact division avoids assuming that three is invertible.
    return (2 * ((pow(4, depth, 3 * modulus) - 1) // 3)) % modulus


def candidate_ancestor_digit(word, base):
    """Infer the width-two compressed ancestor digit from its residue.

Returning a digit does not establish maximal image history or reachability.
None means that the residue is incompatible with every continuing width-two
ancestor. Least-significant-first digits and all leading zeros are retained.
"""
    residue = seed_residue(base, len(word))
    if not word or word[0] != 1 or any(type(d) is not int or not 0 <= d < base for d in word):
        raise ValueError("a valid low-one fixed-width word is required")
    depth, modulus = len(word) - 2, base - 1
    digit = ((sum(word[1:]) - residue) * pow(pow(4, depth, modulus), -1, modulus)) % modulus
    return digit if digit < base // 2 else None


def compressed_step(digits, base):
    """One continuing V -> (V+R(V)+1)+R(V+R(V)+1), or None."""
    width, middle, carry = len(digits), [], 1
    for i in range(width):
        carry, digit = divmod(digits[i] + digits[-1-i] + carry, base)
        middle.append(digit)
    if carry:
        return None
    result, carry = [], 0
    for i in range(width):
        carry, digit = divmod(middle[i] + middle[-1-i] + carry, base)
        result.append(digit)
    return result + [carry]


def two_digit_seed_control(base=1634, map_cap=32):
    """Bounded control over every possible continuing width-two ancestor."""
    seed_residue(base, 2)
    if type(map_cap) is not int or map_cap < 1:
        raise ValueError("a positive map cap is required")
    rows, continuing, stable_total, matches = [], 0, 0, []
    for ancestor in range(base // 2):
        digits, chain, stable, maximum = [ancestor], [[1, ancestor]], 0, 0
        for _ in range(map_cap):
            digits = compressed_step(digits, base)
            if digits is None:
                break
            chain.append([1] + digits)
            continuing += 1
            assert candidate_ancestor_digit(chain[-1], base) == ancestor
            if len(digits) < 3 or (digits[0], digits[-1]) != (base - 4, 1):
                continue
            stable += 1
            radial = [digits[i] + digits[-1-i] for i in range((len(digits) + 1) // 2)]
            depth = next((i for i in range(1, len(radial)) if radial[i] != base - 1), None)
            if depth is not None:
                maximum = max(maximum, depth)
                if depth >= 3:
                    matches.append({"seed_digit": ancestor, "raw_predecessor_depth": len(chain)-1,
                                    "output_width": len(chain[-1]), "decision_depth": depth,
                                    "drive": int(radial[depth] > base-1),
                                    "chain_least_first": [row[:] for row in chain], "radial": radial})
        stable_total += stable
        rows.append({"seed_digit": ancestor, "continuing_maps": len(chain)-1,
                     "stable_states": stable, "maximum_stable_decision_depth": maximum})
    return {"seed_digits": base//2, "per_seed_map_cap": map_cap,
            "continuing_maps_examined": continuing, "stable_states_examined": stable_total,
            "matches": matches, "rows": rows,
            "scope": "Finite controls only; a missing depth-three example is not an all-width bound."}


def seed_constrained_problem(base, predecessor_depth, input_width, *, residue_encoding="or", **kwargs):
    """Add the exact 021 width-dependent modulo-(b-1) condition to a query."""
    problem = completion_problem(base, predecessor_depth, input_width, **kwargs)
    if residue_encoding not in ("or", "urem"):
        raise ValueError("residue encoding must be or or urem")
    count = input_width - 1
    bits = max(problem["bit_width"], (count * (base - 1)).bit_length())
    terms = [f'((_ zero_extend {bits-problem["bit_width"]}) {name})'
             for name in problem["variables"][0]]
    total = terms[0]
    for term in terms[1:]:
        total = f"(bvadd {total} {term})"
    residue = seed_residue(base, input_width)
    if residue_encoding == "urem":
        assertion = f"(assert (= (bvurem {total} (_ bv{base-1} {bits})) (_ bv{residue} {bits})))"
    else:
        choices = [f"(= {total} (_ bv{residue+q*(base-1)} {bits}))" for q in range(count+1)
                   if residue+q*(base-1) <= count*(base-1)]
        assertion = "(assert (or " + " ".join(choices) + "))"
    problem["smt2"] = problem["smt2"].replace("(check-sat)", assertion+"\n(check-sat)")
    problem["seed_modulus_constraint"] = {"modulus": base-1, "input_step": input_width-3,
                                           "residue": residue, "sum_bit_width": bits}
    return problem


def possible_center_digits(language, state):
    """Complete candidate digit centers for a noninitial depth>=2 state.

The delayed-input center equations give at most two candidate digits per
raw source. Candidates are not asserted to accept until center() checks them.
"""
    if language.depth < 2 or state is None:
        raise ValueError("a noninitial raw-image state of depth at least two is required")
    base, predecessor = language.base, language.original.predecessor
    left, right, subset = state
    candidates = set()
    for source in subset:
        if source is None:
            continue
        delayed, first_left, first_right, child = source
        for high in predecessor.high_options(delayed, child):
            middle = 2 * high + first_left - base * first_right
            digit = 2 * middle + left - base * right
            if 0 <= middle < base and 0 <= digit < base:
                candidates.add(digit)
    return tuple(sorted(candidates))


def accepted_centers(language, state):
    candidates = [None, *possible_center_digits(language, state)]
    return [digit for digit in candidates if language.center(digit, state)]
