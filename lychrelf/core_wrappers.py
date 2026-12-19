"""Universal two-source wrappers of exact returning core chains.

Both supplied chains must already satisfy the four core equations.
Shape validation retains leading zeros; it does not certify those equations.
"""


def _validate(chain, base):
    if isinstance(base, bool) or not isinstance(base, int) or base < 2:
        raise ValueError("the base must be an integer at least two")
    if len(chain) != 4 or not chain[0]:
        raise ValueError("a nonempty four-phase core chain is required")
    width = len(chain[0])
    if [len(word) for word in chain] != [width, width+1, width+1, width+2]:
        raise ValueError("incorrect source phase widths")
    if any(isinstance(d, bool) or not isinstance(d, int) or not 0 <= d < base
           for word in chain for d in word):
        raise ValueError("source words must contain digits in the stated base")


def shift_core_chain(chain, base):
    """Advance a valid source chain by one raw core map."""
    _validate(chain, base)
    W, Z, F, Y = map(list, chain)
    return [F, Y, [base-1]+W+[0], [0]+Z+[base-1]]


def wrap_core_chains(outer, inner, base, kind, extension=0):
    """Wrap one same-base returning chain inside another, with r>=0.

If outer/inner core widths are ell/m, output widths are
4ell+m+6+2r (I) and 4ell+m+7+2r (II), followed by relative
phase offsets 1,1,2. No equality of source widths is required.
"""
    _validate(outer, base)
    _validate(inner, base)
    if (isinstance(extension, bool) or not isinstance(extension, int)
            or extension < 0):
        raise ValueError("extension must be a nonnegative integer")
    W, Z, F, Y = map(list, outer)
    V, D, E, H = map(list, inner)
    M, zero = [base-1], [0]
    bar = lambda word: [base-1-d for d in word]
    r = extension
    if kind == "I":
        return [W+zero*(r+1)+bar(F)+M+V+zero+bar(F)+M*(r+1)+W,
                Z+M*r+bar(Y)+D+bar(Y)+zero*r+Z,
                F+zero*(r+1)+bar(W)+M+E+zero+bar(W)+M*(r+1)+F,
                Y+M*r+bar(Z)+H+bar(Z)+zero*r+Y]
    if kind == "II":
        return [W+zero*(r+2)+bar(W)+M+E+zero+bar(W)+M*(r+2)+W,
                Z+M*(r+1)+bar(Z)+H+bar(Z)+zero*(r+1)+Z,
                F+zero*(r+1)+bar(F)+M+V+zero+bar(F)+M*(r+1)+F,
                Y+M*r+bar(Y)+D+bar(Y)+zero*r+Y]
    raise ValueError("wrapper kind must be I or II")
