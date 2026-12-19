# Balanced orbit counts prove uniform extinction above an explicit cutoff

## Results and scope

Every qualifying stationary-positive, two-critical, valuation-two odd-base
reference with N=2b+7>=2^44 has complete first-site pulse extinction by
J-1, with either relative root parity and every earlier boundary history.
The remaining short odd-root range is covered by a new deterministic
orbit theorem, proved by an explicit integer certificate.

The short-range statement itself is:

    N>1280 and N>=60L+328                          (1)

imply extinction for every qualifying odd-root reference, where
L=ord_N(-2), P=L/2, and J=P-2. The inherited long-orbit theorem covers
N>=2^44 and L>=N/1024. Their overlap proves the uniform cutoff. Even
relative root phases already have the stronger inherited cutoff 2^28.

All conclusions concern the same necessary L-pair inverse-prefix relation
for retained-width auxiliary reverse-and-add. They imply its third
normalized reset and exclusion of fourth avoiding chains. They do not
prove unrestricted auxiliary termination, all-width entry, earlier-window
unreachability, or ordinary Lychrel existence. Qualifying N<2^44 have not
all been checked. The arithmetic covering theorem below is separate from
these raw-dynamics consequences.

## 1. Why equal orbit counts add information

Put K=<4> modulo an odd N. Assume gcd(N,30)=1 and 3K=5K. For
z_j=(4^j modulo N)/N, the two finite sets of points 3z_j modulo one
and 5z_j modulo one are identical. Each list visits every point once,
since multiplication by either unit is injective. Consequently their
visit counts in every interval are equal.

This condition is stronger than simultaneous avoidance by two unrelated
cosets. The [paired examples](odd-pulse-four-column-paired-endpoints.md)
show that positivity, antipodality, the modulus congruence, and paired
avoidance can coexist while the two interval histograms differ. The
new proof keeps their exact equality without computing the unknown phase
shift between the two orbits.

The desired scaled coset is 3K=5K, not K itself. The points z_j are
used to encode both multiples in one finite partition. Their actual
starting point is z_0=1/N. An arbitrary translated starting coset
would not supply the small starting point required below.

## 2. A fatal core with the unusable terminal visits removed

Define the closed core E on the unit circle by

    E=[57,91]/512 union [165,199]/512
       union [313,347]/512 union [421,455]/512.     (2)

It lies inside the limiting four-column fatal region, with every
endpoint moved inward by 1/512. Define the punctured region

    H=E minus the four open neighborhoods
       (c-1/4096,c+1/4096),
    c in {9/64,23/64,41/64,55/64}.                (3)

Thus H consists of eight closed intervals. Both E and H are invariant
under x -> 1-x. The punctures are essential for the phase composition:
they remove the only possible core visits too late to apply either
the three- or four-column extinction window.

**Arithmetic covering theorem.** If N>1280, gcd(N,30)=1, and
3K=5K for K=<4> modulo N, then the normalized scaled coset 3K/N
meets H.

Sections 3 and 4 prove this using a finite integer inequality certificate.
The proof applies to composite N without factorization, a lower order
bound, a prime-support assumption, or a distribution estimate.

## 3. Exact finite partition and the recorded certificate

To suppose that both multiples avoid H, remove from the z-circle the
closed intervals

    [(a+k)/q,(b+k)/q],
    q in {3,5}, 0<=k<q, [a,b] a component of H.    (4)

Start a partition with all endpoints of (4), the quarter boundaries,
and every point i/(256q), q in {3,5}, 0<=i<=256q. Add every forward
image under T(z)=4z modulo one. This closure is finite: all endpoints
lie on the lattice with denominator 61440=15*4096, which multiplication
by four preserves.

The partition has 1953 endpoints. Retain an open atom if it is outside
(4); a midpoint test determines this exactly because all hole endpoints
are in the partition. There are 1024 retained atoms and 2160 directed
edges, where an edge i -> j means that T(atom i) contains atom j.
The quarter boundaries make T affine on every atom, and forward closure
makes every image endpoint a partition endpoint. Thus no sampling
approximation is used in the edge relation.

The additional i/(256q) boundaries ensure that, throughout atom i,

    a_i=floor(256*(3z modulo one)),
    b_i=floor(256*(5z modulo one))                 (5)

are constant. Atom zero is exactly (0,1/1280). Its strongly connected
component has 386 vertices and 852 edges. Any closed orbit visiting
atom zero stays entirely in this component.

The [certificate](../results/odd_pulse_balanced_orbit_cover_certificate.json)
records an integer V_i for each of those 386 vertices and an integer
lambda_q for each of the 256 equal bins. For every edge in the component,
the following integer cost is nonnegative:

    C(i,j)=V_i-V_j+lambda_(a_i)-lambda_(b_i)>=0.   (6)

For every nonself edge out of atom zero, its cost is at least one.
There are exactly four such exits, to atoms 1,2,3,5; all four have
cost one. The self-edge has cost zero. The maximum absolute potential
and bin weight are both 27. Every edge inequality is checked directly
using the stored integers and a freshly reconstructed rational graph.

These 852 finite integer comparisons are the computer-assisted component
of the proof. The [verifier](../scripts/validate_odd_pulse_balanced_orbit_cover.py)
uses only standard Python integers and exact fractions. It neither imports
the discovery solver nor accepts a solver status as a proof. A verifier
rejection would invalidate this certificate, regardless of its discovery.

## 4. The certificate forces a visit to the punctured region

Suppose, to the contrary, that 3K/N misses H. Since 3K=5K, both
multiple orbits avoid H, so all z_j lie in retained atoms. There is
no partition-endpoint ambiguity: z_j is a reduced fraction with
denominator N, while every partition endpoint has a reduced denominator
supported only on 2,3,5. For gcd(N,30)=1 and N>1 they cannot coincide.
This exclusion is exact but does not assert a uniform positive clearance.

Because N>1280, z_0=1/N belongs to atom zero. The finite periodic
orbit follows graph edges and returns to that atom, so every vertex
it visits is in the recorded strongly connected component. It must
take a nonself exit from atom zero at least once. Indeed, while it
stays in (0,1/1280), the map is z -> 4z with no reduction modulo
one, and a positive periodic point cannot remain there forever.

Sum (6) around the complete orbit. The V terms telescope. Equality
3K=5K makes the two counts in each of the 256 bins equal, so all
lambda terms sum to zero as well. The total cost must therefore be
zero. But each edge cost is nonnegative and the required exit has
cost at least one. This contradiction proves the arithmetic covering
theorem.

The small starting point is a genuine hypothesis of this argument.
For example the cycle z=(6,7,11,10)/17 is invariant under T, its
3 and 5 multiples are the same set, and both avoid H. That cycle
omits 1/17. Thus the conclusion must not be generalized to an
arbitrary translated coset merely because its histograms balance.

## 5. Insert the core into the exact raw fatal region

Return to a qualifying odd-root reference. Its inherited arithmetic
gives N=4m+9=5 modulo sixteen, gcd(N,30)=1, P=L/2=2 modulo four,
4^(P/2)=-1, and 3K=5K. At even relative phases t=2+2j the modular
coordinate is

    w_t=-3*4^j modulo N.                         (7)

Choose the all-history budget

    S=F(P-6), F(t)=2t-3+4 floor((t-2)/3),
    S<5L/3.                                      (8)

The usable reference class has P>=10. Independently, if P<10 then
P=2 or 6, and the inherited packing bound
N<=2*20^floor(sqrt(P/2)) would imply N<=40, contradicting N>1280.
Thus (8) is well-defined and bounds all histories at even starts
through P-6, including every earlier exceptional contact.

The four-column theorem requires m>=9S+24 and uses A/C radial
interval

    (7m+S-6)/16<=r<=(23m-S-12)/32.

Its modular C and A intervals have real endpoints

    C: [(7N+4S+41)/64, (23N-4S+1)/128],
    A: [(39N+4S+9)/64, (87N-4S-63)/128],         (9)

with ceiling/floor integer rounding; the other two are antipodes.
The A shift from C is (N-1)/2. Comparing (2) with (9) proves
E subset F4/N whenever

    N>=32S+328 and N>=16S+252.                    (10)

Integer residues in the real intervals automatically satisfy the
ceiling/floor bounds. Moreover m>=9S+24 is equivalent to
N>=36S+105. All three inequalities follow from (1) and (8).

Consequently any H visit at an even start t<=P-8 kills the whole
incoming superset within four columns, strictly before J-1=P-3.
It remains to ensure that the covering theorem does not supply only
later visits.

## 6. Audit every terminal phase

Because H is antipodally symmetric, its orbit indicator has period
P/2 under multiplication by four. The even phases 2,4,...,P give
P/2 consecutive indices of (7), so a full-orbit H hit gives a hit
among these phases. The sign in (7) does not matter for H.

The last two phases are outside E. At P and P-2 respectively,

    w_P=(N+3)/4,
    w_(P-2)=(9N+3)/16.

For N>1280 these are near 1/4 and 9/16, away from (2).

At P-4, write

    w_(P-4)=(aN+3)/64,
    a=-3*N^(-1) modulo 64.

For N=5,21,37,53 modulo 64, a is respectively 25,9,57,41.
The a=25 and 57 points are outside E. The a=9 and 41 points lie
within 3/(64N)<1/4096 of the corresponding puncture center, so
they are excluded from H. This is why the punctures were introduced;
the complete root hypotheses alone do not exclude these late core hits.

At P-6, write w=(aN+3)/256. Since N=5 modulo sixteen, a=9 modulo
sixteen. The only possible coefficients that put w/N in E are

    a=41,89,169,217.                              (11)

The perturbation 3/(256N) is too small to cross a core endpoint for
N>1280. Each point in (11) already lies in the old three-column
region F3 with the same budget S. Its C and A intervals are

    C: [(7N+4S+41)/64, (11N-4S-3)/64],
    A: [(39N+4S+9)/64, (43N-4S-35)/64].          (12)

For the four points, the eight endpoint margins, multiplied by 256,
are coefficient*N-16S-constant, with pairs

    (13,161), (3,15), (5,137), (11,39),
    (13,33), (3,143), (5,9), (11,167).

They are all nonnegative if 3N>=16S+143 and N>1280. Condition (1)
and (8) imply this. A three-column extinction beginning at P-6
ends at P-3=J-1, exactly within the required endpoint.

Every possible H hit in the antipodal half-orbit is therefore useful:
it either occurs by P-8 and uses four columns, or occurs at P-6
and uses three. This proves the short odd-root theorem (1), retaining
the actual seed residue and all earlier boundary histories through
the imported local theorems.

## 7. A uniform large-modulus theorem

For qualifying odd-root N>=2^44, split into two cases. If L>=N/1024,
the reviewed antipodal theorem gives extinction. Otherwise

    N-60L-328 > (1-60/1024)N-328 > 0,

where the last inequality holds already at 2^44. Thus (1) holds,
and the new short-orbit theorem gives the same extinction. Qualifying
even-root instances are covered by their inherited cutoff 2^28.

It follows that every qualifying reference with N>=2^44, of either
root parity, has complete incoming-superset extinction by J-1.
The [history and reset composition](odd-two-critical-reset.md) gives
the third normalized reset and fourth avoiding-chain exclusion in
the same necessary L-pair inverse-prefix relation.

There are only finitely many smaller moduli, but their complete
classification is a remaining task. This proof does not replace
that task with a finite experiment or claim an ordinary Lychrel seed.

## 8. Discovery steps and reproducibility

The initial finite graph omitted equal-bin counts and retained many
nonqualifying paired survivor cycles. Adding 64-bin balance to the
unshrunk limiting region reduced the supported circulation graph to
a four-cycle and endpoint self-loops. That alone lacked the inward
margin needed for finite-base memory. With an inward margin 1/512,
64 bins still permitted a larger component. Refining to 256 bins
made the origin exits incompatible with a balanced circulation.

The first certificate used the unpunctured core E. Its partition has
1857 endpoints, 944 safe atoms, and 1960 edges; the origin component
has 248 vertices and 558 edges. It proves a full-orbit encounter but
does not control late terminal hits. The final punctured certificate
retains the contradiction after reopening small neighborhoods of every
unusable terminal core point. Both exact certificates are archived.

Exact rational linear arithmetic in Z3 found the potentials. Two
redundant primal feasibility searches were stopped after the explicit
dual certificate was obtained and independently checked; no conclusion
depends on their completion or on a floating-point optimization result.
The final pure-Python verification command is

```sh
python3 -B scripts/validate_odd_pulse_balanced_orbit_cover.py
```

It checks all 1410 inequalities in the two certificates, every partition
and bin edge condition, terminal arithmetic, core inclusion, and cutoff
overlap. Five selected arithmetic orbits are controls, not the unbounded
proof. The separate independent review reconstructs the final graph on
the integer lattice and verifies the contradiction without importing
the authored graph builder or the discovery solver.

The frozen predecessor is the short-orbit checkpoint, SHA256
f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e.
Its 2156 direct bindings across 2145 distinct non-overview paths are
preserved. No historical raw replay, base scan, or test suite is rerun.
