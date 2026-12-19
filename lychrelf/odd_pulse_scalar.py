"""Exact scalar existence projection until the first outer boundary hit.

The projection is deliberately not continued after a boundary. The supplied
reference sequence must itself stay strictly interior on the processed tail.
"""


def half_base(base):
    if type(base) is not int or base < 3 or base % 2 == 0:
        raise ValueError('an odd integer base at least three is required')
    return base//2


def scalar_targets(base, values, outputs):
    """Project one step from an interior frontier with free second carries."""
    m = half_base(base)
    values = set(values)
    if any(type(value) is not int or not 1 <= value < 2*m for value in values):
        raise ValueError('all source values must be strictly interior')
    outputs = tuple(outputs)
    result = set()
    for rho in values:
        for output in outputs:
            if type(output) is not int or not 0 <= output <= 4*m:
                raise ValueError('outputs must be legal radial symbols')
            delta = output-rho
            if -1 <= delta <= base:
                result.add(base if delta == -1 else -1 if delta == base else delta)
    return result


def boundary_values(base):
    m = half_base(base)
    return {-1, 0, 2*m, base}


def residue_occupancy(base, values):
    """Represent an interior frontier by one residue and at most two levels."""
    m = half_base(base)
    values = set(values)
    if not values or any(not 1 <= value < 2*m for value in values):
        raise ValueError('a nonempty strictly interior frontier is required')
    residues = {value % m for value in values}
    if len(residues) != 1:
        raise ValueError('the values must have a common residue modulo m')
    residue = residues.pop()
    return residue, {(value-residue)//m for value in values}


def occupancy_step(base, residue, levels, constant):
    """The two-level recurrence, including exact first-boundary detection.

    If C-residue=residue_next+k*m, a level h produces levels k+f-h,
    f in {0,1}. Values -1 and b are exchanged before reporting targets.
    """
    m = half_base(base)
    levels = set(levels)
    if not 0 <= residue < m or not levels <= {0, 1}:
        raise ValueError('invalid residue or levels')
    values = {residue+h*m for h in levels}
    if any(not 1 <= value < 2*m for value in values):
        raise ValueError('source levels must be interior')
    if type(constant) is not int or not 0 <= constant <= 3*m:
        raise ValueError('both C and C+m must be legal outputs')
    quotient, following_residue = divmod(constant-residue, m)
    targets = set()
    for h in levels:
        for f in (0, 1):
            value = following_residue+(quotient+f-h)*m
            if -1 <= value <= base:
                targets.add(base if value == -1 else -1 if value == base else value)
    return {'residue': following_residue, 'quotient': quotient,
            'targets': targets, 'boundary': targets & boundary_values(base)}
