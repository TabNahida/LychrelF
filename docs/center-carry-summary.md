# Exact center interfaces and stationary boundary retention

## The spatial interface

Let C be a retained word of width w in any integer base b>=2. Write
B=b^w and let R_w retain all leading zeroes. For alpha,beta in {0,1},
define

    epsilon_alpha, V_alpha = divmod(C+R_w(C)+alpha, B),
    eta_alpha,beta = floor((V_alpha+R_w(V_alpha)+beta)/B).

The center interface is the six-bit table

    Phi(C)=(epsilon_0,eta_00,eta_01,epsilon_1,eta_10,eta_11).       (1)

These are actual carry responses, including the case where the first
addition overflows the center's retained width. Such an inner overflow
need not overflow a surrounding whole word. The empty word has table
001101: both incoming carries pass through. For a single digit c,
put e,v=divmod(2c+alpha,b), then use e and floor((2v+beta)/b).

Suppose an outer pair of sum A surrounds a center with table Phi. For
each alpha and beta compute

    gamma,l = divmod(A+alpha,b),
    e,h     = divmod(A+epsilon_gamma,b),
    U       = l+h,
    delta   = floor((U+beta)/b).

The wrapped table has

    epsilon'_alpha = e,
    eta'_alpha,beta = floor((U+eta_gamma,delta)/b).                (2)

To prove (2), follow the two additions through their low outside column,
the center, and their high outside column. The center's first incoming
carry is gamma, and its second incoming carry is delta. Equation (1)
therefore supplies exactly the two needed outgoing carries. Each source
outside column adds the same opposite sum A, so the particular splitting
of A into two digits is irrelevant. This is valid for arbitrary center
width, including zero, and permits arbitrarily long neutral carry runs.

The [uniform odd-base classification](inner-carry-summary-monoid.md)
proves that there are exactly 16 realizable tables if b=3 modulo4 and
12 if b=1 modulo4, counting the empty word. The full spatial wrapping
maps generate a 20-element transformation monoid. These are statements
about all retained words, not about which states a particular short
kernel can reach in time. The API and composition proof also apply to
even bases; no even-base state-count theorem is asserted here.

## Exact exterior output without a neutral guard

Supply p genuine source pairs A_0,...,A_(p-1), in outside-in order,
and the table of the remaining center. Repeated use of (2) gives the
table at every suffix cut. At cut j use its actual low incoming carries
alpha,beta and the next suffix table to compute l,h,U,gamma,delta as
above. The two second-addition output digits are

    z_j       = (U+beta) mod b,
    z_(n-1-j) = (U+eta_gamma,delta) mod b.

Then continue inward with alpha=gamma,beta=delta. At the outside the
incoming carries are 0 and 1. The whole table's epsilon_0 determines
whether Q is defined, and its eta_01 is the final digit z_n. Therefore
the p output radial pairs are exactly

    z_0+z_n, z_1+z_(n-1), ..., z_(p-1)+z_(n-p+1).                (3)

This index shift matters: Q retains width n+1. One must not pair z_j
with z_(n-1-j) in the final output. A center table plus p source pairs
determines p output pairs, including every previously unresolved neutral
case. Computing the suffix tables and outputs takes linear time in p
with a fixed finite carry alphabet. Computing the actual center table
still requires access to the center, or an independently proved summary.

The reusable [implementation](../lychrelf/center_carry_summary.py) returns
definedness, the p output sums, the two outside digit sequences in old
pair indexing, and the appended carry. It does not manufacture the next
center table from this information. The [six tests](../tests/test_center_carry_summary.py)
cover complete small words at every cut, leading zeroes, arbitrary digit
splits, long neutral runs, empty centers, and temporal nonclosure.
The [independent review](center-carry-summary-review.md) uses a separate
whole-integer implementation and also proves a stronger all-radius
temporal obstruction.

## An exact last-pair test for a stationary prefix

Let S be the positive odd-base stationary root from the frozen
[stationary-ray theorem](auxiliary-stationary-rays.md), repeated as
necessary. Supply a finite source whose first p>=1 radial pairs equal
S_0,...,S_(p-1), followed by any retained center C. Let the stationary
raw state at the cut after p pairs be

    q_p=(a,c,d,e,h),

where a and c are the inward low and high first-addition carries, d and
e are the analogous second-addition carries, and h is the pending high
output digit. Let U* be the stationary first-sum radial sum at pair p-1,
recorded as `second_sum` by `root_cycle`. Then Q is defined, the first
p-1 pairs persist, and all p pairs persist if and only if

    epsilon_a(C)=c,
    and, only when U*=b-1, eta_a,d(C)=e.                         (4)

This refines the established one-pair-loss buffer theorem; the buffer
theorem itself is not new. Away from a critical second-addition phase,
one actual center carry settles whether the last prescribed pair is
lost. At a critical phase a second carry is needed. In particular, a
matching source prefix need not erode, and a freely guessed high carry
does not prove persistence.

Here is a proof of the additional iff statement. The frozen buffer proof
shows that root inputs are never b-1. It also fixes the second outgoing
high carry at the pair immediately outside the last supplied pair: if
that preceding pair is critical, the following root symbol forces its
carry even for an uncertain inner completion. The outside terminal
second carry is always one, covering p=1 as well.

Put E=epsilon_a(C) and Delta=E-c. The actual first-sum radial sum at
the last pair is U=U*+Delta. Write beta for the
stationary low second carry entering that pair, and let

    delta  = floor((U+beta)/b),
    delta* = floor((U*+beta)/b),
    H_in   = eta_a,delta(C),
    H      = floor((U+H_in)/b),
    H*     = floor((U*+e)/b).

The final prescribed output pair differs from its stationary value by

    Delta - b*(delta-delta*) + (H-H*).                           (5)

This combines the last low output digit with the preceding high digit;
the farther high outgoing carry is fixed as just described. If Delta=1,
then H>=H*, since U+H_in>=U*+e. The expression is positive if the low
carry stays fixed, and at most 2-b<0 if it increases. If Delta=-1,
the reversed inequalities likewise prevent zero. Positive odd roots
have b>=5, so these inequalities are strict. Thus equality requires
Delta=0. For Delta=0, H=H* is automatic unless U*=b-1. In that neutral
case H=H_in and H*=e. Once Delta=0 is forced, delta=d, so H_in is
the eta_a,d entry in (4). The sign argument has not assumed that the
actual second carry entering C equals d before that equality is proved.

At a cut after a whole S block, q_p is the root (0,0,1,1,1) and the
last pair is noncritical. Condition (4) reduces to epsilon_0(C)=0,
recovering the earlier exact padding domain. It adds a precise test at
every other cut, without asserting that these center carries evolve
autonomously in time.

The [boundary checker](../scripts/verify_stationary_carry_boundary.py)
compares (4) with the exact spatial API for all realizable tables and
every phase in its saved bounded collection. It independently realizes
table witnesses and reconstructs selected complete words using the old
integer Q implementation. Those controls support the proof; they are
not the reason its quantifiers extend to all positive odd roots.

## Scope

The spatial interface and (4) do not classify the interiors of actual
K3 or K4 trajectories at their return horizons. Even an arbitrary fixed
outside digit window, retained width, and exact remaining-center table
fail to determine the next such state. The uniform counterexample in the
[review](center-carry-summary-review.md) and the
[actual-trace study](valthree-carry-summary-collisions.md) make this failure
explicit. No new whole-return-graph acyclicity theorem, arbitrary Q
termination theorem, or ordinary Lychrel construction follows here.
