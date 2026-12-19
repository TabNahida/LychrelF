"""Exact finite-middle dynamics for prescribed binary exterior walks."""

from .binary_zero_buffer import reverse_width


def middle_step(width, low, high, middle, middle_width):
    if type(width) is not int or width < 1:
        raise ValueError("width must be a positive integer")
    if type(middle_width) is not int or middle_width < 0:
        raise ValueError("middle_width must be a nonnegative integer")
    b, c = 1 << width, 1 << middle_width
    if any(type(value) is not int for value in (low, high, middle)):
        raise ValueError("digits and blocks must be integers")
    if not (0 <= low < b and b//2 <= high < b and 0 <= middle < c):
        raise ValueError("blocks do not have the required widths")
    bottom = low+reverse_width(high, width)
    alpha, next_low = divmod(bottom, b)
    total = middle+reverse_width(middle, middle_width)+alpha
    carry, remainder = divmod(total, c)
    top = high+reverse_width(low, width)+carry
    overflow = int(top >= b)
    high_tail, next_high = (top % 2, top//2) if overflow else (0, top)
    return {"low": next_low, "high": next_high,
            "middle": high_tail*c+remainder, "middle_width": middle_width+overflow,
            "low_carry": alpha, "high_carry": carry, "overflow": overflow,
            "inserted_high_bit": high_tail}


def assemble(width, low, high, middle, middle_width):
    # The step's validation also accepts an empty middle.
    middle_step(width, low, high, middle, middle_width)
    return (high << (width+middle_width))+(middle << width)+low


def realize_walk(walk, middle, middle_width):
    width = walk["width"]
    trace = []
    low, high = walk["raw_steps"][0]["source"]
    initial = assemble(width, low, high, middle, middle_width)
    for index, expected in enumerate(walk["raw_steps"]):
        assert expected["source"] == [low, high]
        actual = middle_step(width, low, high, middle, middle_width)
        source = {"low": low, "high": high, "middle": middle, "middle_width": middle_width}
        if actual["high_carry"] != expected["carry"]:
            return {"compatible": False, "initial": str(initial), "trace": trace,
                    "failure": {"raw_step": index, "source": source,
                                "expected_high_carry": expected["carry"], "actual": actual}}
        assert actual["overflow"] == expected["overflow"]
        assert [actual["low"], actual["high"]] == expected["target"]
        number = assemble(width, actual["low"], actual["high"], actual["middle"], actual["middle_width"])
        palindrome = number == reverse_width(number, number.bit_length())
        trace.append({"raw_step": index, "source": source, "actual": actual,
                      "number": str(number), "palindrome": palindrome})
        low, high, middle, middle_width = (actual[name] for name in ("low", "high", "middle", "middle_width"))
    return {"compatible": True, "initial": str(initial), "trace": trace,
            "final_middle": middle, "final_middle_width": middle_width,
            "final": trace[-1]["number"]}


def reset_walk(width):
    if type(width) is not int or width < 3:
        raise ValueError("the reset and recovery require width >= 3")
    b = 1 << width
    states = [(0, 3*b//4-1), (b-3, 3*b//4), (0, 3*b//4),
              (3, 3*b//4), (6, 3*b//4)]
    return {"width": width, "raw_steps": [
        {"source": list(states[i]), "target": list(states[i+1]),
         "carry": carry, "overflow": i % 2}
        for i, carry in enumerate((1, 1, 0, 0))]}


def true_buffer_depth(number):
    if type(number) is not int or number <= 6:
        raise ValueError("a positive integer larger than six is required")
    word = bin(number)[2:]
    if not word.startswith("11") or number % 8 != 6:
        raise ValueError("the integer does not have the required endpoint prefixes")
    low = ((number-6) & -(number-6)).bit_length()-1
    high = next((index for index, bit in enumerate(word[2:], 2) if bit == "1"), len(word))
    return {"low_depth": low, "high_depth": high,
            "common_depth": min(low, high, len(word)//2)}


def trajectory_control(seed=201487878, raw_steps=4096):
    number, optional, palindromes, pair_states = seed, [], [], []
    for index in range(raw_steps):
        if index % 2 == 0:
            pair_states.append(number)
        before = number.bit_length()
        number += reverse_width(number, before)
        if index % 2 == 0:
            optional.append(number.bit_length()-before)
        if number == reverse_width(number, number.bit_length()):
            palindromes.append(index+1)
    segments, start, failure = [], 0, None
    prefix = [1, 0, 1, 0, 1, 1]
    while start+6 <= len(optional):
        bad = next((j for j, expected in enumerate(prefix) if optional[start+j] != expected), None)
        if bad is not None:
            failure = {"cluster_start_pair": start, "pair_index": start+bad,
                       "raw_addition_one_based": 2*(start+bad)+1,
                       "expected_optional_overflow": prefix[bad], "actual_optional_overflow": optional[start+bad]}
            break
        following = next((i for i in range(start+6, len(optional)) if optional[i]), None)
        if following is None:
            break
        gap = following-start-6
        if gap < 4:
            failure = {"cluster_start_pair": start, "short_gap": gap}
            break
        first, last = pair_states[start], pair_states[following]
        segments.append({"start_pair": start, "next_start_pair": following, "double_gap": gap,
                         "start": str(first), "next_start": str(last),
                         "start_depth": true_buffer_depth(first), "next_depth": true_buffer_depth(last)})
        start = following
    return {"seed": str(seed), "raw_steps": raw_steps, "final": str(number),
            "final_bit_length": number.bit_length(), "palindrome_steps": palindromes,
            "optional_overflow_pair_indices": [i for i, bit in enumerate(optional) if bit],
            "initial_normalized_segments": segments, "first_normal_form_failure": failure}
