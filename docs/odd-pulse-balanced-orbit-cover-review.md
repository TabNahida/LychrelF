# Independent review of the punctured balanced orbit-cover theorem

## Verdict and scope

The punctured scaled-coset encounter theorem in the
[balanced orbit-cover package](odd-pulse-balanced-orbit-cover.md) passes
independent mathematical and exact computational review. No blocking
finding was identified for this theorem. The conclusion is precise:

> Let N>1280, gcd(N,30)=1, and K=<4> modulo N. If 3K=5K, then the
> scaled coset 3K, represented in (0,1) after division by N, meets the
> punctured region H defined below.

The origin coordinate is 1/N. The statement does not assert that every
translate cK has this encounter property, or directly that K itself
meets H. The equality of the two scaled cosets is essential to the
argument. The temporal transfer from an encounter to a usable raw
extinction window is reviewed separately; this review does not replace
that transfer proof or claim unrestricted auxiliary termination.

This reviewer did not author the balanced orbit-cover package. The
companion [independent checker](../scripts/review_odd_pulse_balanced_orbit_cover.py)
reconstructs the punctured graph on an integer lattice, without importing
the author's graph code or an optimization solver. Its
[saved report](../results/odd_pulse_balanced_orbit_cover_independent_review.json)
binds the reviewed files, this note, and the checker by SHA-256. The
author's report source bindings are also checked. No historical suite,
old graph, raw pulse replay, or broad base scan is rerun.

The frozen checkpoint remains
`results/short_orbit_pulse_checkpoint_verification.json`, SHA-256
`f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e`.
Only new reviewer-owned files are written.

## 1. The exact punctured region

The core consists of the four closed intervals

    [57,91]/512, [165,199]/512, [313,347]/512, [421,455]/512.

Remove the open interval of radius 1/4096 around each of

    9/64, 23/64, 41/64, 55/64.

The resulting eight closed intervals H, with common denominator 4096,
are exactly

    [456,575], [577,728], [1320,1471], [1473,1592],
    [2504,2623], [2625,2776], [3368,3519], [3521,3640].

The list is invariant under x -> 1-x. This explicit list verifies both
the puncture width and its orientation; it does not replace the holes
by their unpunctured core. The possible choice of including puncture
boundary points will not affect a qualifying unit orbit, by Section 2.

For T(z)=4z modulo one, paired avoidance requires every orbit point z
to avoid every inverse interval

    [(a+k)/m,(b+k)/m],
    m in {3,5}, 0<=k<m, [a,b] a component of H.             (1)

The partition also contains all inverse boundaries of the 256 bins
for 3z and 5z, all quarter boundaries, and the forward T-closure of
these points. Consequently a single open atom has constant membership
in each inverse hole and constant bin labels for both coordinates.
Testing one interior point classifies the whole atom for these purposes;
it is not a sampling approximation to a variable condition.

## 2. No qualifying unit orbit is lost at a partition endpoint

All initial endpoints and their forward images lie on the rational
lattice with denominator

    D=15*4096=61440.

Indeed, inverse hole endpoints have denominator dividing 3*4096 or
5*4096; inverse bin boundaries have denominator dividing 3*256 or
5*256; quarter boundaries are also on this lattice. Multiplication by
four modulo one preserves it. Thus every reduced endpoint denominator
has prime support contained in {2,3,5}.

For gcd(N,30)=1, the point `(4^j mod N)/N` has reduced denominator
exactly N. Equality with an endpoint would force N to divide 61440.
Coprimality and N>1280 exclude this possibility. The orbit also never
equals zero or one. Therefore a hypothetical paired-avoiding orbit is
represented completely by the retained open atoms, with no omitted
endpoint case. Half-open bin conventions likewise have no effect on
its histogram.

This is an endpoint exclusion, not an assertion of a fixed positive
distance from a boundary. The graph theorem uses a fixed punctured
region and needs no such distance estimate. Any later finite-memory
transfer still has to justify its own interval containment and phase
conditions.

## 3. Independent exact graph reconstruction

The reviewer implementation represents an endpoint e by the integer
D*e. It forms the inverse intervals in (1), inserts the inverse bin
boundaries, and repeatedly maps each endpoint integer q to 4q modulo D.
This construction is independent of the author's Fraction implementation.

For an open source atom `(a/D,b/D)`, the quarter boundaries guarantee
one branch q=floor(4a/D). Its image is exactly

    ((4a-qD)/D,(4b-qD)/D).

The right endpoint may equal one; retaining it as the right-hand limit
rather than reducing it to zero is necessary on a branch ending there.
Both image endpoints belong to the closed endpoint list. Every retained
target atom between them is therefore a possible graph edge. Integer
arithmetic also verifies the constancy of both histogram-bin labels on
the entire source atom.

The strongly connected component containing the origin atom is obtained
by intersecting forward reachability from that atom with backward
reachability to it. No SCC output or state membership from the author
is trusted as an input.

| Quantity | Independent result |
| --- | ---: |
| Partition endpoints, including 0 and 1 | 1953 |
| Retained open atoms | 1024 |
| Edges in the entire retained graph | 2160 |
| Vertices in the origin component | 386 |
| Edges in the origin component | 852 |

The first atom has endpoints 0 and 48/61440=1/1280. Its non-self
successors in the origin component are atoms 1, 2, 3, and 5, where
atom indices refer to consecutive endpoints of the whole partition.
These results agree exactly with the authored punctured graph.

## 4. The integer dual is an exact finite certificate

For each source atom i, let a(i) and b(i) be the respective 256-bin
labels of 3z and 5z. The saved integer arrays assign a potential V_i
to every vertex in the origin component and a bin weight lambda_r to
each of the 256 bins. For every component edge i -> j, define

    C(i,j)=V_i-V_j+lambda_a(i)-lambda_b(i).                 (2)

The independent checker establishes all 852 inequalities

    C(i,j)>=0,
    C(0,j)>=1 whenever j!=0.                              (3)

The certificate contains exactly the independently recovered component's
vertex set and exactly 256 integer bin weights. The maximum absolute
potential and maximum absolute bin weight are both 27. Of the 852 edge
costs, 670 are zero. Each of the four non-self exits from atom 0 has
cost exactly one, and its self-loop has cost zero. Thus (3) is checked
by finite integer arithmetic, not by a solver status, a tolerance, or
numerical rounding. Discovery by a solver is not part of the trusted
proof step. This is not represented as a proof-assistant formalization.

## 5. The closed-walk contradiction proves the theorem

Suppose that 3K=5K avoids H. Let p be the multiplicative order of four
modulo N and set

    z_j=(4^j mod N)/N, 0<=j<p.

Both 3z_j and 5z_j modulo one then avoid H. Section 2 places every
z_j in one retained open atom i_j, and these atoms form a closed walk
of length p. Since N>1280, z_0=1/N lies in atom 0. Every vertex on
the walk is reachable from atom 0 and can reach atom 0, so the entire
walk lies in the checked origin component.

The closed walk has at least one non-self exit from atom 0. Otherwise
it stays there at every step. On that atom the map is exactly z -> 4z,
without reduction modulo one. Periodicity would imply

    4^p*z_0=z_0,

which is impossible for z_0>0 and p>0. By (3), summing the edge costs
around the walk therefore gives a number at least one.

On the other hand, summing (2) gives zero. The potential terms telescope
on a closed walk. Since N is coprime to 3 and 5, multiplication by
either is a bijection on its scaled copy of K. Equality 3K=5K thus
makes the two lists of coordinates identical as multisets. In each
of the 256 bins their counts agree, giving

    sum_j lambda_a(i_j) = sum_j lambda_b(i_j).

The total cost is consequently zero, a contradiction. Hence 3K=5K
meets H. Nothing in this argument requires N to be prime, a particular
order parity, or a cyclic ambient unit group.

## 6. Scope retained at the interface to extinction

The graph proof concerns the full scaled coset. To infer extinction,
one must additionally identify that coset with the actual critical
reference coordinates, choose a usable phase, and place the punctured
core in the finite fatal interval with its actual memory budget.
Deleting late terminal neighborhoods is part of that later argument;
the independent graph computation above confirms that the necessary
punctures really are present in the certified hole.

The existence of an avoiding translate does not contradict this result.
For example, an unrelated translate need not contain 1/N or pass through
the origin component. Similarly, two different paired cosets can have
unequal bin counts and invalidate the cancellation used in Section 5.
These are genuine hypotheses of the theorem, not missing graph states.
