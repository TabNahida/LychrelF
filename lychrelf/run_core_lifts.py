"""Run-extended universal lifts of exact returning core chains.

The input is a known valid chain W, Z, F, Y with relative widths 0,1,1,2.
This module validates digit/width shape; it does not certify the input
core equations. See docs/run-core-lifts.md for their all-base preservation.
Words are most significant digit first and retain all leading zeros.
"""


def run_lift_blocks(chain, base, kind, extension=0):
    """Return four equal-width phase blocks for A_m or B_m, m >= 0."""
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("base must be an integer >= 2")
    if (isinstance(extension, bool) or not isinstance(extension, int)
            or extension < 0):
        raise ValueError("extension must be a nonnegative integer")
    if len(chain) != 4 or not chain[0]:
        raise ValueError("a nonempty four-phase core chain is required")
    ell = len(chain[0])
    if [len(w) for w in chain] != [ell, ell+1, ell+1, ell+2]:
        raise ValueError("incorrect phase widths")
    if any(not isinstance(d, int) or isinstance(d, bool) or not 0 <= d < base
           for word in chain for d in word):
        raise ValueError("digits must be integers in the base")
    W, Z, F, Y = map(list, chain)
    M = [base-1]
    complement = lambda word: [base-1-d for d in word]
    if kind == "A":
        r = extension + 1
        blocks = [W + [0]*r + complement(F) + M*r,
                  Z + M*(r-1) + complement(Y) + [0]*(r-1),
                  F + [0]*r + complement(W) + M*r,
                  Y + M*(r-1) + complement(Z) + [0]*(r-1)]
    elif kind == "B":
        s = extension + 2
        blocks = [W + [0]*s + complement(W) + M*s,
                  Z + M*(s-1) + complement(Z) + [0]*(s-1),
                  F + [0]*(s-1) + complement(F) + M*(s-1),
                  Y + M*(s-2) + complement(Y) + [0]*(s-2)]
    else:
        raise ValueError("kind must be A or B")
    assert len(set(map(len, blocks))) == 1
    return blocks


def palindromic_run_lift(chain, base, symbols):
    """Lift by a palindrome of (kind, extension) symbols, including empty."""
    symbols = list(symbols)
    if symbols != symbols[::-1]:
        raise ValueError("the block-symbol sequence must be a palindrome")
    # Validate the source shape even for the empty symbol sequence.
    run_lift_blocks(chain, base, "A", 0)
    blocks = [run_lift_blocks(chain, base, kind, extension)
              for kind, extension in symbols]
    return [sum((row[phase] for row in blocks), []) + list(tail)
            for phase, tail in enumerate(chain)]
