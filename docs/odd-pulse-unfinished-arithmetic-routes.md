# Unfinished arithmetic routes beyond the family extinction theorem

## Purpose and status

The [infinite-family theorem](odd-pulse-family-extinction.md) uses a short
half-period and an even signed-root visit. The arguments below were
considered for the remaining qualifying odd bases. They are recorded to
preserve intermediate reasoning, not as additional proved extinction
theorems. The exact carry and reachability conditions identified here
remain part of any proposed extension.

## Character sums for the formal digit discrepancy

The [cocycle formulas](odd-pulse-critical-root-cocycle.md) express the
formal memory through the parity of base-four digits of 3/N. One possible
route is to reinterpret the digit parity as a parity function on the
modular orbit. If w'=4w-aN with a=floor(4w/N) and N odd, then

    w' = a modulo two.

Thus the signed digit contribution is f(w')=2*(w' mod2)-1. This
function changes sign under w' -> N-w'. An incomplete orbit sum over
K=<4> could be expanded in the characters of the cyclic group K.
Extending those characters to the full unit group and averaging the
extensions could then reduce the problem to complete sums of f against
Dirichlet characters. The sign relation suggests only characters odd
under multiplication by -1 contribute.

For a primitive odd character, a complete parity-weighted sum can be
rewritten in terms of a half-interval character sum. Standard Gauss-sum
methods are a possible source of square-root cancellation, but no explicit
bound with all required constants is supplied here. Imprimitive characters
would additionally require careful treatment of their conductors and
primes dividing N but not the conductor. An inclusion-exclusion approach
was considered for that step.

The proposed order of magnitude was

    O(2^omega(N)*sqrt(N)*log(N)*log(|K|)),

where omega(N) counts distinct prime divisors. This is a target estimate,
not a proved inequality in this repository. The Fourier normalization,
extension multiplicities, conductor reduction, and explicit constants
must all be established before using it. A useful estimate would have to
control a prefix sum, not merely a full-period sum whose cancellation
is already explained by antipodal symmetry.

Even a successful sublinear estimate for the formal s_t^0 would leave
the actual memory s_t=s_t^0+4Z_t. The established worst-case correction
bound is linear in elapsed phase. A character-sum estimate for the
reference cannot by itself remove exceptional-history corrections.
Either those corrections need a sharper arithmetic constraint, or a
proof must establish a suitable boundary-free prefix. This is the
unresolved connection between the analytic idea and raw pulse extinction.

## Boundary spacing and exact lifting

An earlier tentative recovery argument has now become the
[two-interior-state recovery theorem](odd-pulse-fiber-recovery.md).
The remaining question is whether actual qualifying pulse trajectories
have enough interior states between their boundary contacts, or obey a
restricted alternative that also allows exact lifting.

A possible classification starts by listing the smaller inner outputs C
that permit consecutive scalar boundary contacts. The tentative list
considered was {0,m-1,2m+1,3m}. It was not completed as a classification
with all raw fibers, phase parities, and endpoint exchanges checked.
It must not be used as an exhaustive theorem. Extreme output values
can be related to predecessors of small signed coordinates such as 5/2
and 7/2, suggesting that orbit membership may constrain such contacts.
The raw counterexample with only one interior state already proves that
scalar continuation alone is insufficient in general.

## Modulo eight and the odd local witnesses

The switch-free formal recurrence gives a stronger phase congruence than
the common modulo-four class:

    even t: s_t^0-2d_t = 2t-5 modulo eight,
    odd t:  s_t^0 = 9-2t+2c_t modulo eight.

The even identity follows because each two-step increment of s-2d is
either 4 or -4 and starts at -1 at t=2; the odd identity follows by the
next one-column update. Actual exceptional histories add 4Z_t, so this
deterministic modulo-eight class cannot be imposed on every switched
path without also tracking Z_t modulo two.

In the 6661-family, a positive-root visit relative to critical A is
1 modulo four, and its negative partner is 3 modulo four. The local
positive-root memory -1 matches the switch-free phase residue. The
simple complemented construction has root memory +1, whereas the
negative-root formal phase residue is 5 modulo eight. This is compatible
with the proved local theorem, which claims only the common modulo-four
class and absolute memory bounds.

One possible local adjustment adds 4*(-1)^j to memory and 2*(-1)^j to
rho at offset j. Adjacent scalar sums and the memory recurrence are
unchanged; sufficiently generous interior margins retain local legality.
The adjusted negative-root memory is 5 and has the desired modulo-eight
residue. This observation still does not match the exact formal center
or prove critical-seed reachability. Neither the family extinction proof
nor the current odd-local theorem relies on this adjustment.

## The next proof obligation

The remaining general question is whether the actual critical-seed
frontier can survive until J. For even visits the
[centered criterion](odd-pulse-centered-root-criterion.md) now combines
the exact formal digit count with the correction interval, proving the
fourteen archived even cases. Its uniform satisfaction remains unproved.
For odd visits, local windows show why
the incoming history matters: arbitrary locally legal initial rows can
survive for an arbitrarily prescribed finite radius. A proof there must
use a constraint imposed by the earlier seed history, a later obstruction,
or a different global invariant.
