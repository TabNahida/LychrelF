"""Necessary sparse parameter labels for early K3 failure or head acquisition.

These are necessary filters, never transition or termination certificates.
They cover all odd m and odd labels 1<=T<=2m-1 in base b=2m+1.
The special head means the numeric pair sum b-3; an existing stationary
root is not assumed by this arithmetic API.
"""
from dataclasses import dataclass
from typing import Iterator


@dataclass(frozen=True)
class EarlyLabels:
    modulus: int
    horizon: int
    event: str
    count: int
    start_residue: int
    residue_step: int

    def __iter__(self) -> Iterator[int]:
        """Yield distinct legal odd labels without allocating the full set."""
        residue = self.start_residue
        for _ in range(self.count):
            yield residue if residue % 2 else residue+self.modulus
            residue = (residue+self.residue_step) % self.modulus


def early_labels(base, horizon, event='failure') -> EarlyLabels:
    """Candidates for a first failure, or head b-3, by a given map number.

    For m>=3, failure by H>=3 requires at most min(m,3*2**(H-3))
    labels; H=1 has none and H=2 has only the candidate T=2m-1.
    Head b-3 by H>=2 requires at most min(m,3*2**(H-2)) labels;
    no initial K3 acquires that head at its first map. Base three is
    a special small case and uses the single available parameter.
Candidate membership proves neither event. Complete arithmetic on all
returned labels, combined with the theorem, settles the specified early
event for every K3 label in this one base.
"""
    if type(base) is not int or base < 3 or base % 4 != 3:
        raise ValueError('base must be an integer at least three, congruent to three modulo four')
    if type(horizon) is not int or horizon < 1:
        raise ValueError('horizon must be a positive integer')
    if event not in ('failure', 'head'):
        raise ValueError("event must be 'failure' or 'head'")
    m = (base-1)//2
    if horizon == 1 and (event == 'failure' or m >= 3):
        return EarlyLabels(m, horizon, event, 0, 0, 0)
    if m >= 3 and event == 'failure' and horizon == 2:
        return EarlyLabels(m, horizon, event, 1, m-1, 0)
    if m == 1:
        return EarlyLabels(m, horizon, event, 1, 0, 0)
    exponent = horizon-1 if event == 'failure' else horizon
    # The saturation test avoids constructing 2**H for enormous H.
    count = m if exponent >= m.bit_length()+2 else min(m, 3 << (exponent-2))
    if count == m:
        # The necessary set is the full residue ring; order has no meaning.
        return EarlyLabels(m, horizon, event, m, 0, 1 % m)
    half_inverse = pow(2, -1, m)
    step = -pow(pow(2, exponent, m), -1, m) % m
    first_e = pow(2, exponent-2, m)
    if event == 'head':
        first_e += 1
    start = (-half_inverse+first_e*step) % m
    return EarlyLabels(m, horizon, event, count, start, step)
