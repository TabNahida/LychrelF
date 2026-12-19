"""Closed frontiers before the first pulse-tail threshold.

The local theorem does not assert root reachability or uniform extinction.
Its proof is in docs/odd-pulse-logarithmic-transient.md.
"""


def memory(phase):
    if type(phase) is not int or phase < 2:
        raise ValueError('an integer relative phase at least two is required')
    return 3 * 2**(phase-1) - 2*phase - 1


def check_parameter(half):
    if type(half) is not int or half < 27 or half % 4 != 3:
        raise ValueError('m must be at least 27 and congruent to three modulo four')


def safe_last_phase(half):
    """Last T >= 3 satisfying H_T + 6 <= m; two if no such T exists."""
    check_parameter(half)
    phase = max(2, half.bit_length()-3)
    while phase > 2 and memory(phase)+6 > half:
        phase -= 1
    while memory(phase+1)+6 <= half:
        phase += 1
    return phase


def frontier(half, phase):
    """Exact normalized seed-tail frontier within the proved safe range."""
    check_parameter(half)
    h = memory(phase)
    if phase == 2:
        return {(1, 0, e, (half-1)//2) for e in (0, 1)}
    if h+6 > half:
        raise ValueError('the phase is outside the proved safe range')
    if phase % 2:
        return {(0, 1, e, (half+h)//2) for e in (0, 1)}
    return {(1, d, e, ((1+2*d)*half-h)//2)
            for d in (0, 1) for e in (0, 1)}


def reference(half, phase):
    """Reference first carries and normalized coordinate in the safe range."""
    frontier(half, phase)
    z = 3 * 2**(phase-2)
    return (1, 0, z-2) if phase % 2 else (0, 1, 2*half+2-z)


def output_alphabet(half, phase):
    """Output choices in the column from phase to phase + 1."""
    frontier(half, phase+1)
    z = 3 * 2**(phase-2)
    constant = half+1-z if phase % 2 else z-1
    return constant, constant+half


def three_a_killer(half, reference_rho, discrepancy):
    """A sufficient even-phase, three-column A-block extinction condition.

    The current scalar frontier must be contained in the two returned
    source values. No eventual encounter of this condition is asserted.
    """
    check_parameter(half)
    if any(type(value) is not int for value in (reference_rho, discrepancy)):
        raise ValueError('the reference and discrepancy must be integers')
    if discrepancy % 2 != 1:
        raise ValueError('the doubled discrepancy must be odd')
    r, s, m = reference_rho, discrepancy, half
    refs = (r, 2*m-2*r, 4*r-2*m, 6*m-8*r)
    sources = (r+(s-m)//2, r+(s+m)//2)
    alpha = (5*m+2-4*r-s)//2
    beta = (8*r-5*m-4+s)//2
    gamma = (15*m+6-16*r-s)//2
    applies = (all(1 <= value <= m-1 for value in refs)
               and all(1 <= value <= 2*m-1 for value in sources)
               and m+2 <= alpha <= 2*m-1
               and 1 <= beta <= m-2 and gamma >= 2*m+2)
    return {'applies': applies, 'source_values': sources,
            'reference_values': refs, 'alpha': alpha, 'beta': beta,
            'gamma': gamma,
            'outputs': tuple((C, C+m) for C in
                             (3*m+1-r, m-refs[1]-1, 3*m+1-refs[2]))}
