"""Exact convex offset envelopes for fixed carry suffix center forms.

A convex relaxation gives uniform base bounds for all forms with a
positive leading norm coefficient. Nonpositive forms require a separate
arithmetic argument; this module never treats the envelope as exact support.
"""

from fractions import Fraction
from math import gcd, isqrt


def convex_hull(points):
    """Return the counterclockwise convex hull of integer pairs."""
    points = sorted(set(points))
    if len(points) <= 1:
        return points

    def cross(origin, left, right):
        return ((left[0]-origin[0])*(right[1]-origin[1])
                -(left[1]-origin[1])*(right[0]-origin[0]))

    def half(rows):
        out = []
        for point in rows:
            while len(out) >= 2 and cross(out[-2], out[-1], point) <= 0:
                out.pop()
            out.append(point)
        return out

    return half(points)[:-1] + half(points[::-1])[:-1]


def affine_zonotope(baseline, increments):
    """Take the convex hull of every Boolean subset sum without enumerating it."""
    polygon = [tuple(baseline)]
    sizes = []
    for u, v in increments:
        polygon = convex_hull(polygon + [(d+u, e+v) for d, e in polygon])
        sizes.append(len(polygon))
    return polygon, sizes


def vertical_interval(polygon, d):
    """Exact rational slice, including vertices and vertical edges."""
    if len(polygon) == 1:
        if polygon[0][0] != d:
            raise ValueError("vertical line misses the polygon")
        return (Fraction(polygon[0][1]),)*2
    values = []
    for (x1, y1), (x2, y2) in zip(polygon, polygon[1:]+polygon[:1]):
        if min(x1, x2) <= d <= max(x1, x2):
            if x1 == x2:
                values.extend((Fraction(y1), Fraction(y2)))
            else:
                values.append(Fraction(y1) + Fraction(d-x1, x2-x1)*(y2-y1))
    if not values:
        raise ValueError("vertical line misses the polygon")
    return min(values), max(values)


def lattice_interval(polygon, d):
    """Necessary integer interval satisfying the genuine carry congruence."""
    low, high = vertical_interval(polygon, d)
    low = -((-low.numerator)//low.denominator)
    high = high.numerator//high.denominator
    low += (-d-low) % 3
    high -= (d+high) % 3
    return low, high


def positive_norm_envelope(form, increments):
    """Certify each d-column with J squared greater than H.

    The hypothesis d+e=0 modulo three comes from the genuine carry
    potential. The input must be a genuine fixed-suffix affine model;
    constructing or verifying that model is the caller's responsibility.
    """
    a, c, d0, e0 = form
    polygon, sizes = affine_zonotope((d0, e0), increments)
    step = gcd(*(u for u, _ in increments))
    if not step:
        raise ValueError("at least one nonzero d increment is required")
    low_d, high_d = min(d for d, _ in polygon), max(d for d, _ in polygon)
    assert (low_d-d0) % step == 0
    h, shift = 4*a*a+2*a*c+4*c*c, 2*a+8*c
    rows, remaining = [], []
    for d in range(low_d, high_d+1, step):
        low_e, high_e = lattice_interval(polygon, d)
        if low_e > high_e:
            continue
        j = 15*d+shift
        if j*j <= h:
            remaining.append([d, low_e, high_e])
            continue
        e = low_e if j > 0 else high_e
        k = 15*e-shift
        qa, qb, qc = 8*(j*j-h), 16*j*k-29*h, 8*k*k-38*h
        discriminant = qb*qb-4*qa*qc
        boundary = max(2, (-k//j)+1, -qb//(2*qa)+1,
                       (-qb+isqrt(max(0, discriminant)))//(2*qa)+1)
        assert (j*boundary+k)*j > 0
        assert qa*boundary*boundary+qb*boundary+qc > 0
        assert 2*qa*boundary+qb > 0
        rows.append([d, low_e, high_e, boundary-1])
    if not rows:
        raise ValueError("there are no positive-leading-coefficient columns")
    return {"polygon": [list(point) for point in polygon],
            "prefix_hull_vertex_counts": sizes, "d_lattice_step": step,
            "H": h, "linear_shift": shift,
            "bounded_row_order": ["d", "minimum_e", "maximum_e", "maximum_base"],
            "bounded_columns": rows, "nonpositive_columns": remaining,
            "maximum_base": max(row[-1] for row in rows),
            "exact_support_claimed": False}
