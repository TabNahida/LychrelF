# Four-column paired avoidance: endpoint exclusion and a new infinite family

## Results and scope

This note studies the four-interval limiting hole of the
[four-column theorem](odd-pulse-short-memory-fatal-words.md), not the
smaller three-column hole studied in the previous package. It proves:

1. Unit orbits of moduli coprime to 30 never meet any endpoint of
   a dyadic paired-avoidance partition, including dyadic histogram
   refinements. Thus these endpoints can be omitted without losing
   a qualifying periodic orbit.
2. The exact unrefined paired graph has one potentially realizable
   cyclic component with 34 vertices. Its two other cyclic components
   have only excluded endpoint periodic realizations.
3. The new hole still admits an unbounded family of two different
   avoiding unit cosets, with the required modulus congruence, odd
   antipodal half-period, and stationary positivity. The family fails
   actual same-orbit membership. Its failure is visible as an exact
   unequal count in one fixed dyadic bin.

The last point is an obstruction to a relaxation, not a counterexample
to actual odd-root extinction. The same-orbit condition is stronger
than the paired carry relation and the other listed conditions. No
full actual-root covering theorem or raw pulse survivor is asserted.

The frozen baseline is `results/short_orbit_pulse_checkpoint_verification.json`,
SHA-256 `f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e`.
Only this new package is written. No old graph, historical suite,
raw-tail scan, or broad search across bases is rerun.

## 1. The new limiting region and the finite containment

With x=w/N, the limiting four-column region is

    F4_infinity=[14,23]/128 union [41,50]/128
                 union [78,87]/128 union [105,114]/128. (1)

It is closed and antipodally symmetric, with total length 9/32.
For a finite memory budget S>=1, the exact region in the four-column
theorem has the following integer endpoints:

| Component | Lower endpoint | Upper endpoint |
| --- | --- | --- |
| C | ceil((14N+8S+82)/128) | floor((23N-4S+1)/128) |
| -A | ceil((41N+4S+63)/128) | floor((50N-8S-18)/128) |
| A | ceil((78N+8S+18)/128) | floor((87N-4S-63)/128) |
| -C | ceil((105N+4S-1)/128) | floor((114N-8S-82)/128) |

For example, substituting m=(N-9)/4 into the C interval gives lower
endpoint `(7N+4S+41)/64` and upper endpoint
`(23N-4S+1)/128`. The A shift is `(N-1)/2`; subtraction of the
opposite endpoints from N gives the two reflected intervals. Since
S>=1, every lower correction is positive and every upper correction
negative. The finite region divided by N is consequently contained
in (1). Avoidance of (1) implies avoidance of every such finite region.

## 2. Endpoint exclusion for any dyadic refinement

Write T(z)=4z modulo one. To require both `3T^j(z)` and `5T^j(z)`
to avoid (1), remove all intervals

    [(l+k)/a,(r+k)/a],
    a in {3,5}, 0<=k<a, [l,r] a component of (1).    (2)

The unrefined Markov partition contains these endpoints, the quarter
points, and all their forward images under T. Every endpoint has
reduced denominator dividing `15*2^7=1920`. Forward multiplication
by four introduces no new denominator factor.

More generally, suppose a fixed refinement uses only dyadic hole
endpoints and dyadic bins for 3z and 5z, with denominator dividing
2^d, d>=2. Their pullbacks and forward images all have denominator
dividing `15*2^d`. Thus this assertion also applies to arbitrarily
fine dyadic histogram refinements and dyadic inward adjustments of
the hole. It does not depend on which finite graph implementation
is used.

Now let N>1, `gcd(N,30)=1`, and c be a unit modulo N. The canonical
coordinate `c/N` has reduced denominator exactly N. It cannot equal
an endpoint of denominator dividing `15*2^d`: that would force
`N divides 15*2^d`, contrary to coprimality and N>1. It also cannot
be zero or one. Every point `c*4^j/N modulo one` is a unit coordinate,
so the entire orbit avoids all partition endpoints.

This removes an endpoint exception for qualifying periodic orbits;
it is not a uniform positive clearance theorem. If an endpoint is
a/b, the elementary separation bound is only

    |c/N-a/b|>=1/(bN).

Such an O(1/N) bound does not by itself dominate a finite memory
margin of order S/N. A proof using a shrunken hole still has to
justify that shrinkage or establish a separate finite clearance.

## 3. The exact F4 paired graph and its endpoint-only components

Partition the circle using (2), the quarter points, and forward
endpoint closure. Retain an open atom if its midpoint is outside
(2), and draw an edge when T maps that atom across a retained
target atom. Exact rational construction gives

    139 endpoints, 66 retained open atoms, 116 directed edges.

The cyclic strongly connected components have sizes 34, 2, and 2.
This is a new graph for (1); it is not the old 102-state graph.
The 34-state component is preserved by complementation. It admits
odd-length paths from every one of its atoms to the complementary
atom, including paths with the numerator cancellation needed to
remove a factor of five from a rational antipodal orbit.

The two small components can be disposed of analytically. Their
atoms are respectively

    (3/16,1/5) <-> (51/64,4/5),
    (1/5,13/64) <-> (4/5,13/16).                   (3)

Within either component the branch digits must alternate 0 and 3.
On the lower atom the two-step map is `T^2(z)=16z-3`. Any periodic
point of an iterate of this map must equal 1/5, since

    T^(2q)(z)=16^q*z-(16^q-1)/5.

Its companion is 4/5. Both are excluded partition endpoints, not
points of the open atoms in (3). Hence neither component realizes
an interior periodic orbit. A unit periodic orbit with denominator
coprime to 30 that avoids the paired hole must lie entirely in the
34-state component.

As a small exact control, `z=13/3277` has antipodal half-period seven
and half-word `0001000`. Both 3z and 5z avoid (1) for the entire
period. Its denominator is coprime to 15 and it satisfies positivity,
but N is 13 modulo sixteen and `3/5 not in <4>`. It disproves the
tempting stronger claim that odd antipodality and removing denominator
factors three and five make this paired graph empty.

## 4. An unbounded family with the correct modulus and positivity

Choose

    h=25u,   u positive,   gcd(u,30)=1,
    N=(4^h+1)/125,   K=<4> modulo N,
    z=183/N=22875/(4^h+1).                         (4)

The arithmetic proof in Sections 3,4,6 of the frozen
[paired-avoidance note](odd-pulse-short-orbit-paired-avoidance.md)
already applies to these N. It establishes, uniformly,

    N=5 modulo 16, gcd(N,15)=1,
    |K|=2h=2 modulo four, 4^h=-1,
    ord_N(-2)=4h=4 modulo eight,
    5 not in <-2>, 3/5 not in K.                   (5)

For clarity, the order argument uses the fact that a proper odd
divisor d of h is at most h/3, whereas
`N>4^(h-4)+1>4^d+1`. The positivity and ratio exclusions use bounded
quotients in `125N=4^h+1`, not a scan of enormous groups. The
stronger restriction `3 does not divide u` in (4) is new and makes
183 a unit: 3 is already excluded from N, and `ord_61(4)=30`.
Indeed

    4^30=1, 4^15=-1, 4^10=47, 4^6=9 modulo 61.

These values certify the exact order. If 61 divided `4^h+1`, then
h would be 15 modulo thirty, forcing 3 to divide h. That is
excluded in (4). Thus 183,549,915 are all units modulo N.

At h=25 this construction is

    N=9007199254741,
    z=183/9007199254741.

The base-four integer 22874, padded to length 25, is

    0000000000000000011211122.                     (6)

For the affine half-return `T^h(z)=4^h*z-A`, the antipodal equation
is `z=(A+1)/(4^h+1)`. Word (6) gives A+1=22875. A bounded search
of length-25 paths with this numerator's factor-125 cancellation
found the witness; the following proof is independent of that search
and covers all h in (4).

## 5. Full F4 avoidance, including a limiting boundary approach

Put M=4^h+1 and A=22875. For a in {3,5}, and 0<=j<h, set r=h-j.
The exact identity is

    a*4^j*z=a*A/4^r-a*A/(4^r*M).                   (7)

For r=1,...,10 the fractional parts of the first term are:

| r | a=3 | a=5 |
| ---: | ---: | ---: |
| 1 | 1/4 | 3/4 |
| 2 | 1/16 | 7/16 |
| 3 | 17/64 | 7/64 |
| 4 | 17/256 | 199/256 |
| 5 | 17/1024 | 711/1024 |
| 6 | 3089/4096 | 3783/4096 |
| 7 | 3089/16384 | 16071/16384 |
| 8 | 3089/65536 | 48839/65536 |
| 9 | 68625/262144 | 114375/262144 |
| 10 | 68625/1048576 | 114375/1048576 |

Nineteen entries are strictly outside (1), with minimum distance

    delta=7/64-114375/1048576=313/1048576.           (8)

The remaining entry is exactly the lower endpoint 7/64, at a=5,r=3.
It must be handled by direction, not by claiming a positive limiting
margin. The second term in (7) is strictly positive and is subtracted,
so the actual point lies strictly below that lower endpoint. It
remains above zero.

For all other entries the error satisfies

    0<a*A/(4^r*M)<=114375/(4M)<2^(-35)<delta,        (9)

since h>=25 and 114375<2^17. No wrap through zero occurs: the
dyadic first term has fractional part at least `1/4^r`, whereas
the error is smaller than `1/4^r` because `a*A<M`. Thus subtracting
the error leaves all nineteen entries outside the closed hole.

For r>=11, the whole first term is at most
`114375/4^11<7/64`, so these earlier points also avoid (1).
The second half-period consists of the complements of the first
because `4^h=-1 modulo N`. Symmetry of (1) proves avoidance on
the entire period.

Therefore the full unit cosets `549K` and `915K` avoid the limiting
four-column region and, by Section 1, every finite F4 satisfying the
local theorem's hypotheses with S>=1.
This family really survives the new paired relaxation; the earlier
231K/385K family was caught by F4 and is not reused here.

## 6. The precise failure of the same-orbit condition

The cosets are distinct because (5) excludes `3/5 in K`. The
starting factor 183 is not in K either. To verify the latter
uniformly, suppose after reduction by `4^h=-1` that

    4^j=qN+epsilon*183,
    0<=j<h,  epsilon in {-1,1}, 0<=q<=31.

The quotient bounds follow from N being much larger than 183 and
`(4^(h-1)+183)/N<32`. Multiplication by 125 gives

    125*4^j=q*4^h+q+22875*epsilon.

For j>=8 the nonzero remainder has magnitude at most 22906,
less than `4^j`, and cannot be divisible by it. For j<=7 the
power is at most 16384, differs from 183, and is below N-183;
neither sign can give the proposed congruence. Thus 183 is absent
from K. The witness cannot be converted to the actual critical
orbit by a phase shift.

There is also a directly observable obstruction to same-orbit
membership. Let B be the fixed bin `[3/64,4/64)`. Uniformly in
the family,

    #{x in 549K: x/N in B}=2,
    #{y in 915K: y/N in B}=0.                     (10)

For 549K, the two first-half points are the a=3 entries r=2 and
r=8 in the table, with their subtracted errors. The first is just
below 1/16; the second is just above 3/64, with margin
`17/65536` before the tiny error. No other listed entry belongs
to B. The a=5 entries give none. Earlier r>=11 points lie below
3/64, and none of the first-half points lies in the complementary
bin `(60/64,61/64]`; therefore the reflected half contributes no
additional visits to B. These statements follow directly from the
table and the signed error bounds.

Two sequences that are rotations of one another must have equal
counts in every fixed bin. Equation (10) rules out that property
without a discrete-log calculation. This is why exact marginal
balance is a stronger necessary restriction than the relation
`5x=3y modulo one` alone. The latter holds throughout the witness.

## 7. Exact controls and remaining proof dependency

    python3 -B scripts/odd-pulse-four-column-paired-controls.py

The companion constructs only the new F4 graph, classifies its
two endpoint-only components, checks endpoint denominator exclusion,
and verifies the displayed half-words and dyadic table. It checks
three selected family members h=25,175,275, including the complete
small-order cosets, unit and positivity conditions, finite-region
avoidance, and the bin imbalance (10). The unbounded arguments are
the algebra above, not an inference from these three members.

A successful actual-root proof must add the same-orbit restriction
or a consequence strong enough to eliminate the remaining paired
language. Endpoint exclusion removes one technical gap for dyadic
graph certificates, but it does not itself provide finite memory
clearance or balanced-marginal feasibility conclusions.
