# Compatible centers, compact critical jumps, and a persistent second pair

This continuation resolves the two-map compatibility question left by the
[preceding checkpoint](odd-kernel-dwell-provenance-continuation.md).
Every intermediate word in the uniform critical-prefix projection is
attained on one actual two-map trajectory. An explicit arithmetic family
then gives unbounded jumps across bases with only logarithmic initial
width. A separate necessary condition sharpens the persistent-head
alternative for hypothetical infinite auxiliary orbits.

All statements concern retained-width auxiliary Q. If R_n reverses
exactly n base-b digits, including zeroes, put V=X+R_n(X). The map is
defined when V<b^n and sends (X,n) to (V+R_n(V)+1,n+1). These results do
not construct a new ordinary reverse-and-add Lychrel number, prove an
infinite finite-seed Q orbit, or settle the prescribed K3/K4 return
horizons. The broad research goal remains active.

## 1. Every projected intermediate has one compatible center

Let b=2m+1>5 be stationary-positive, with first critical reference index
j. Set p=j+2 and T=S[:p], where S is the stationary radial reference.
Let ell count the consecutive B/C reference classes immediately before
j. The inherited [projection theorem](critical-prefix-two-predecessor-projection.md)
lists exactly 3(ell+1) possible intermediate prefixes C in a raw chain
W -> C -> T. Previously each of its two edges had a separate finite
closure; the evolving center had not been matched between the edges.

The [actual-attainment theorem](critical-prefix-actual-two-step-attainment.md)
now proves that every listed C occurs in an actual trajectory

    X -> Q(X) -> Q^2(X)

with initial retained width 2p+1, intermediate radial prefix C, and
final radial prefix T. Conversely every such actual trajectory with
initial width at least 2p projects into the inherited list. Thus the
projection is exact for compatible two-step histories, when initial
width may vary under that guard. No projected intermediate is removed.

The key identity retains the pending high output digit. Suppose a raw
prefix path ends at (a,d,e,f,k), leaving input center I of width w.
Writing B=b^w, closure means

    I+R_w(I)+a=dB+V,
    V+R_w(V)+e=fB+O.

The next center is exactly J=O+kB, of width w+1. Choosing a single
source-center digit makes this same J satisfy the next row's required
first carry. There is no independent choice of a new center between
the two maps. Eight affine cases prove legality for all m>=4, and
the actual next second carry selects the remaining permitted endpoint.

For the 2ell+1 intermediates ending in mode N, an empty source center
has the wrong next first carry. Initial width 2p+1 is therefore minimal
for these words within the class of initial widths at least 2p.
No minimum is asserted for the other endpoints or below that width
guard, where new radial pairs may be born.

All nontrivial intermediates C!=T give a fresh critical-prefix entry
on the second map, crossing the first critical cut with growth at
least three. Independent controls at bases 51, 65, 75, 147 and 515
check 42 complete trajectories: 37 fresh entries and five retentions,
84 literal maps and 3,828 addition columns. Their finite observed
growths are controls for the uniform proof, not its justification.

## 2. A compact explicit family with unbounded jumps across bases

For each integer r>=0, set

    nu=24r+9,  b=5*2^nu-5,  p=nu+2.

The [compact-family theorem](compact-unbounded-critical-jumps.md)
constructs a finite word X of width 2nu+5 such that, on its actual
two-map history X -> Y -> Z, the exact stationary-prefix lengths are

    E(X)=0,  E(Y)=0,  E(Z)=nu+2.

Thus Y is itself an actual Q image, and its next map acquires nu+2
matching pairs at once. The jump is unbounded across this base family.
The initial width is exactly 2*log2((b+5)/5)+5. The construction writes
only the needed reference prefix; it never enumerates the full root
cycle. Its final center [b-3,b-4,b-3] gives the next radial pair 2b-6,
different from the next stationary symbol b+2, so E(Z) is exact.

The arithmetic family and unbounded interval lengths already occur in
the inherited [full-period center theorem](odd-interval-centers.md),
whose construction has width 2L+1 for full reference period L. The new
result is the explicit O(nu)-width realization and its exact jump,
without constructing that full period. It is not a claim of unbounded
jumps in a single fixed base or of K3/K4 ancestry.

The digit-addition producer checks nu=9,33,57,105,249, with ten maps
and 3,734 columns. A separately written whole-integer reviewer checks
the first four parameters, eight maps and 1,720 columns. All twelve
overlapping complete words and the associated reference data agree.
The all-parameter argument is symbolic: modular positivity, the
explicit reference prefix, the carry-state parity cycle, and center
closure. Finite parameter controls do not establish the unbounded claim.

## 3. A stronger necessary condition for a persistent head

For every odd b>=19, suppose an actual infinite Q orbit eventually
keeps outside radial sum b-3. The [second-pair theorem](odd-persistent-head-second-pair.md)
proves that its second sum X must eventually always lie in

    [b+4,(3b-3)/2] union [(3b+7)/2,2b-6].

In base 19 this is [23,27] union {32}. The image-adjacency identity
excludes the competing value b+3: for an image Y=Q(Z) of width at least
six, with both heads b-3 and second sum at most b+3, the head changes
within seven more maps, or within six when b>=25. This is a head-exit
bound, not a Q-termination bound, and optimality is not asserted.

The second pair need not quickly become stationary. A base-19 actual
trajectory has twelve consecutive image states with head 16 and
second sums

    25,27,32,24,25,27,32,24,26,30,20,17.

The next head is 15. Its first eight states traverse a nonconstant
four-cycle twice; none of the twelve second sums is the stationary
value 23. This finite witness does not supply arbitrarily many
traversals or an infinite compatible cycle.

Complete bounded controls cover 59,839 source radial profiles,
29,913 persistent-head images, 24,634 exact second-pair recurrences,
1,232 image-adjacency cases at b+3, 416 third-pair trap recurrences,
and 10,355 finite head-exit bounds. Independent integer arithmetic
and column carries agree. For b=16t+3, the inherited infinite-orbit
dichotomy now has a sharper persistent-head branch, but neither that
branch nor infinitely many visits to summary 000000 is excluded.

## 4. Verification and remaining questions

The [checkpoint](../results/odd_kernel_compatible_center_verification.json)
binds every new proof, script and report, preserves 2,494 prior direct
non-overview file bindings, and permits changes only to the two overview
documents among inherited artifacts. Reproduce the integration review:

```sh
python3 -B scripts/check_odd_kernel_compatible_center.py
```

The integration review rechecks the saved affine center certificates,
replays the 42 actual histories with independent digit arithmetic,
compares both compact-family implementations, and replays the finite
second-pair witness. Separate mathematical reviews cover the uniform
proofs. Inherited broad suites and large inverse-language products
are not repeated.

The immediate unresolved questions concern longer temporal ancestry
and the actual short-kernel initial conditions. Exact two-step
attainment does not make arbitrary paths in the containing prefix
graph compatible. Likewise, the nonconstant second-pair cycles still
depend on carries supplied by an evolving center. The new compact
examples rule out a width-independent jump bound uniform across bases;
they leave fixed-base bounds, short-kernel entry horizons and infinite
survival open.
