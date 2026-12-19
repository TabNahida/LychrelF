# An integer memory bound through pulse-tail endpoints

## Result and remaining arithmetic problem

The [exact pulse-tail reduction](odd-pulse-memory.md) leaves an outer
raw carry row reading one of two outputs, C_t or C_t+m, in base b=2m+1.
Its first critical site has relative phase zero, complemented to A if
needed, and its explicit seed is at phase two. This note proves:

1. Every actual outer path has an exact lifted integer memory through
   all four normalized boundary values, including exceptional switches.
2. Its absolute memory is at most 6t-11 at relative phase t. Without
   exceptional switches the sharper bound is 2t-3.
3. The complete normalized frontier has at most 24(3t-5) rows, also
   after boundary hits. This is linear in elapsed phase, independent
   of the base; it can be combined with the unrestricted 8(b+2) bound.
4. A sufficiently early reference visit to the explicit A/D interval
   below forces extinction within three columns, without assuming
   that the earlier outer path avoided endpoints.

The reference must stay in the interior region required by the frozen
tail reduction. In the stationary-positive, two-critical, valuation-two
setting, let i1<i2 be the absolute critical indices. Its absolute endpoint
is i2-2; throughout this note the corresponding relative endpoint is
J=i2-i1-2=L/2-2, where L is the root period. The conclusions concern the
incoming-superset tail, not a new root-reachability assertion. No proof
is given that every qualifying reference visits the sufficient interval
early enough. Uniform extinction, the third normalized reset, and a new
ordinary reverse-and-add Lychrel number remain unproved.

## Exact reference-dependent coefficients

Write (c,d,r) for the current reference first carries and normalized
value, and (d,D,r') for its successor. On the noncritical tail, direct
substitution in the stationary recurrence gives

    r'=2m(1+d)-2r-c-D+2d.                            (1)

Let S=r+r'. The smaller available output C satisfies

    C-S=mK+epsilon,                                 (2)

where the two phase cases are

| Relative phase t | K | epsilon |
| --- | --- | --- |
| even | 1-3d | 1-2d |
| odd | d-1 | c+D-1 |

In particular |epsilon|<=1. Here is the complete calculation. At an
even phase the retained inner first carries are (c,1-d), so

    C=(r'-c-D)/2+b(1-d)=3m+1-md-r-c-D.

Subtracting S=2m(1+d)-r-c-D+2d gives the even line in (2). At an odd
phase those first carries are (1-c,d), with next high carry 1-D. Thus

    C=(r'+c+D-2)/2+bd=m-1-r+(3m+2)d,

and subtraction gives the odd line. These identities retain every
constant term; the carry-dependent epsilon is not discarded as a
small approximation.

## Lift through arbitrary legal second-carry switches

For a raw source (a,d_outer,e,f,p), put rho=p+e-f. Its normalized
value is always in [-1,b], even when a full-fiber quotient is no
longer available. Write its target low second carry as E and put
z=E-f, so z is -1, zero, or one. The raw column identity is

    rho+rho'=y+(b+1)z,
    y=C+beta*m,  beta in {0,1}.                     (3)

On each actual path introduce odd integers s,h by

    rho=r+(s+h*m)/2,
    s_2=1, h_2=-3.                                 (4)

The seed values are exact because r_2=2m-1 and rho_2=(m-1)/2.
Combining (2)-(4), with b+1=2m+2, gives the exact updates

    s'=-s+2*epsilon+4z,
    h'=2K+2*beta-h+4z.                              (5)

For example twice (3), after subtracting 2S, reads

    s+s'+m(h+h')=2mK+2epsilon+2beta*m+4mz+4z,

which proves both coordinates in (5). This is an induction assigning
an annotation to every actual path. It does not assert that arbitrary
formal choices of beta and z satisfy raw digit legality. Both s and h
remain odd. Because the switch correction is divisible by four, every
history at a fixed phase has the same s modulo four, even when its
integer s differs from other histories.

From |epsilon|<=1 and |z|<=1,

    |s_(t+1)| <= |s_t|+6,
    |s_t| <= 1+6(t-2)=6t-11.                        (6)

Ordinary boundary values rho=0 or 2m do not invalidate (3)-(6).
Exceptional values rho=-1 or b do not invalidate them either. Unlike
the [first-hit scalar quotient](odd-pulse-scalar-projection.md), this
pathwise lifted identity makes no claim that second carries are free
after such a boundary.

## Exact switch-free discrepancy and the missing carry correction

When z=0 throughout a path, s is independent of the chosen output
bits. Its recurrence is

    s_(t+1)=-s_t+2-4d_t                     (t even),
    s_(t+1)=-s_t+2c_t+2d_(t+1)-2             (t odd).  (7)

Consequently |s_t|<=2t-3. At even phases put P_t=s_t-2d_t. Since
c_(t+1)=d_t, the two-column update is exactly

    P_2=-1,
    P_(t+2)-P_t=8d_t-4,
    P_(2n)=-1+4*sum_(j=1)^(n-1)(2d_(2j)-1).         (8)

The common scalar residue is

    rho = (2r+m+s)/2 modulo m.                      (9)

The factor one-half in (9) denotes ordinary integer division of an
even numerator, not an inverse of two modulo 2m. Equations (7)-(9)
recover the accumulated carry discrepancy from the earlier reduction.

One tempting shortcut is false: s_(t+2)-s_t need not equal 8d_t-4.
There is an additional term 2(d_(t+2)-d_t). It vanishes on the initial
alternating B/C itinerary, which can hide the error in early controls.
Subtracting 2d before accumulating is necessary. With switches, (8)
becomes

    P_(t+2)-P_t=8d_t-4+4(z_(t+1)-z_t).              (10)

In particular P_t=-1 modulo four at every even phase on every path.
No common residue modulo m is asserted after exceptional branching.

## A frontier bound after endpoints

At phase t the lift s is in one residue class modulo four and in
[-B,B], where B=6t-11. Thus there are at most

    floor(2B/4)+1 = 3t-5                            (11)

possible memory integers. For a fixed s, h varies over odd integers,
so successive possible rho in (4) are spaced by m. The legal interval
[-1,2m+1] has length 2m+2, strictly less than 3m for m>=27. It contains
at most three such values. Each rho has at most four first-carry pairs
and two low second carries. Therefore

    normalized rows <= 24(3t-5),
    raw rows <= 48(3t-5).                           (12)

Different annotations can represent the same raw row; that only makes
this union bound less sharp. It does not require tracking all distinct
histories. The useful combined normalized bound is

    min(8(b+2), 24(3t-5)).                           (13)

Before the first boundary, the sharper frozen bound is 16. Afterward
(12) replaces reliance on a base-sized state space with an elapsed-time
bound. These are upper bounds, not claims that every counted state is
reachable.

## Early extinction independent of earlier endpoint history

Assume m>=35, t is even, and the current reference is A with

    21m/32 <= r <= 43m/64,
    16(6t-11) <= m.                                (14)

Then the full tail is empty at phase t+3. The same conclusion holds in
reference D after replacing r by 2m-r.

To prove it, (6) gives |s|<=m/16 separately on every path. The complete
normalized legal range [-1,2m+1] forces h in {-1,1}: if h<=-3, then
rho<=-51m/64<-1, whereas h>=3 gives rho>=17m/8>2m+1. The remaining
two values r+(s-m)/2 and r+(s+m)/2 are strictly interior. Thus each
individual history meets the robust three-column criterion proved in
[the logarithmic-transient note](odd-pulse-logarithmic-transient.md).
For clarity its intermediate candidate values are

    alpha=(5m+2-4r-s)/2,
    beta*=(8r-5m-4+s)/2,
    gamma=(15m+6-16r-s)/2.                          (15)

Here beta* is an integer coordinate, unrelated to the output bit beta.
On (14), alpha is between m+2 and 2m-1, beta* between 1 and m-2, and
gamma>=2m+2. The only possible scalar sets in three successive columns
are contained in {alpha}, {beta*}, and the empty set. Every rejected
difference lies outside [-1,b]; no endpoint branch is erased. This
holds for every allowed s independently, so their union is empty.

The proof of (14) consequently requires no prior endpoint exclusion.
Its remaining premise is an arithmetic visit of the actual reference
orbit to this interval by the stated phase. A visit at a larger phase
cannot be justified using (6) alone. The criterion is sufficient, and
is not asserted necessary for the observed tails to die.

## Failed finite-cover shortcut and reproduction

A separate scaling-limit model drops 1/m and assumes s/m tends to
zero. With u=r/m, the reference map becomes
u'=2(1+floor(u))-2u. Divide (0,2) into four open half-unit intervals;
the legal odd h values are respectively {1,3}, {-1,1}, {-1,1}, and
{-3,-1}. Its exact formal subset transition is h'=2K+2beta-h,
intersected with the legal set at the target u.

This limiting symbolic language has the following explicit surviving
four-cycle. Every row advances to the next, and the last to the first:

| Phase parity | u | Legal retained h values |
| --- | ---: | --- |
| even | 16/15 | {-1,1} |
| odd | 28/15 | {-3,-1} |
| even | 4/15 | {1,3} |
| odd | 22/15 | {-1,1} |

Substitution in u'=2(1+floor(u))-2u checks all four reference steps.
The values of K are -2, zero, one, zero, respectively; applying the
displayed subset transition checks the occupancies. Thus the simpler
abstract language admits infinite paths, and cannot establish uniform
extinction by claiming every arbitrary symbolic itinerary dies.

This is a failed proof shortcut, not a finite-base counterexample. The
scaling limit omits constants, endpoint strips, and the qualifying
root itinerary. The integer theorem above never uses it as a premise.
The explicit four-cycle retains the obstruction without relying on
an empirical finite-graph report.

The independent validator advances annotated complete raw columns with
the frozen sum/difference solver. It checks (2)-(6), exact path
annotations, residues modulo four, and frontier bounds both before
and after known endpoint events. Focused algebraic tests separately
reconstruct (2) from the reference and inner carry recurrences, test
the corrected two-column sum, and check the sufficient early interval
for every memory value within its bound at selected parameters.

    python3 -B -m unittest tests.test_odd_pulse_lifted_memory -v
    python3 -B scripts/validate_odd_pulse_memory_lift.py

No earlier checkpoint file is modified, and no finite control is used
as the premise for an unbounded conclusion.
