# Independent arithmetic and terminal review of the balanced-cover proof

## Review conclusion

The [punctured balanced-cover certificate](../results/odd_pulse_balanced_orbit_cover_certificate.json)
and its [proof composition](odd-pulse-balanced-orbit-cover.md) with the
existing exact local extinction theorems pass independent review.
Within the qualifying stationary-positive, two-critical, valuation-two,
odd-root first-pulse setting, they prove extinction by `J-1` whenever

    N>=max(1281,60L+328).                            (1)

Together with the already reviewed long-orbit theorem, this proves
the same conclusion for every qualifying odd-root modulus `N>=2^44`.
There is no residual short-order assumption at that cutoff. All earlier
ordinary and exceptional boundary histories are retained. These are
statements about the specified first-pulse auxiliary problem, not
ordinary Lychrel existence, all odd bases, or earlier local-window
unreachability.

The review reconstructs the graph independently using exact rational
arithmetic and forward/backward reachability. It imports neither the
producer's graph routines nor a solver. The integer certificate under
review has SHA-256
`257ff27c0b1eefd5d2b49b28bd169b0d87dc54a9a4d6233b32167d3244d75df2`.
Its punctured entry equals the discovery record reviewed initially;
the wrapper also retains a separate unpunctured discovery certificate.
This independent review verifies the punctured entry used in the proof.
The separate [arithmetic package](odd-pulse-same-orbit-arithmetic-bounds.md)
preserves the frozen 2156 bindings and 2145 distinct paths, and supplies
the checked terminal inequalities used below.

## 1. The balanced cover and the exact finite graph

Put `T(z)=4z modulo1`. Start with the four core intervals

    [57,91]/512, [165,199]/512,
    [313,347]/512, [421,455]/512.

From these remove the closed intervals of radius `1/4096` centered,
respectively, at `9/64,23/64,41/64,55/64`, and take the interiors
of the eight remaining pieces. Denote their union by H. This set
is antipodal: `1-H=H`.
The producer's H includes the interval endpoints. Those endpoints
cannot be unit orbit points under the hypotheses below, so the open
and closed conventions give the identical arithmetic statement.

For a contradiction, suppose a finite multiplicative orbit
`K=<4> modulo N`, normalized by dividing its canonical representatives
by N, avoids H after both multiplication by 3 and multiplication by 5.
The forbidden set in z consists exactly of

    ((a+k)/m,(b+k)/m),
    (a,b) a component of H, m in {3,5}, 0<=k<m.     (2)

The partition starts with the endpoints of (2), the quarter points,
and all points `i/(m*256)` for m=3,5. Close this finite set under T.
Its exact closure contains 1953 endpoints. Every endpoint denominator
has prime factors only 2,3,5, and T takes every endpoint to another
endpoint. Thus T maps an open atom to a consecutive union of open
atoms and endpoints, with no wrap inside an atom. The 256-bin labels
of `3z modulo1` and `5z modulo1` are constant on each entire atom.

There are 1024 safe atoms. The graph keeps an edge from a safe atom
to every safe atom in its image. Its strongly connected component
containing atom zero has 386 vertices and 852 edges. Atom zero is
exactly `(0,1/1280)`. The companion obtains this component as the
intersection of forward and backward reachable sets; it does not use
the producer's component implementation.

Write the two bin labels of atom i as `b3(i),b5(i)`. The certificate
provides 386 integer vertex potentials V and 256 integer bin weights
lambda. For each of the 852 edges, the independently checked cost is

    V(i)-V(j)+lambda(b3(i))-lambda(b5(i))>=0.        (3)

The four nonself exits from atom zero, to atoms 1,2,3,5, all have
cost exactly one. The minimum cost over all component edges is zero.
These are exact integer inequalities, not approximate LP residuals.

## 2. Why the certificate proves a hit for every qualifying orbit

Assume `N>1280`, `gcd(N,30)=1`, and `3K=5K`. Every member of K
is a unit modulo N, so its normalized reduced denominator is N.
It cannot equal a partition endpoint. The point `1/N` lies in
atom zero. The complete periodic orbit containing it is a closed
walk in the safe graph under the avoidance assumption, and therefore
lies wholly in the component containing atom zero.

Sum (3) around this closed walk. The potentials telescope. The
bin terms also sum to zero, because multiplication by 3 and by 5
give the same finite set `3K=5K`, hence the same empirical counts
in every bin. Thus the sum of all edge costs is exactly zero.

The orbit must leave atom zero. If it never did, its successive
positive coordinates would be multiplied by four without wrap;
they could not form a finite periodic orbit. Consequently at least
one strictly positive exit cost occurs. This contradicts the zero
sum of nonnegative costs. Some point of `3K` or `5K` lies in H.
Since the two sets coincide, `3K` itself hits H.

This reasoning uses only the supplied integer inequalities. Finding
them with a solver creates no solver dependency in their verification.
Using a single common bin potential is essential: separate unrestricted
bin weights for the two distributions would not telescope to zero.

## 3. Translate the hit to the actual critical half-orbit

In the actual odd-root setting, `-1 in K`, `3/5 in K`, and therefore
`3K=5K`. The canonical critical coordinate is `w_0=-3/4 modulo N`.
Its even-phase orbit is exactly

    {w_0*4^j modulo N}=3K.                          (4)

Here both `-1` and `1/4` belong to K. Antipodal translation is
the phase shift P, with `P=L/2` even and `J=P-2`. Since H is
antipodal, a hit in the complete even-phase orbit has a representative
at an even phase

    0<=t<=P-2.                                    (5)

The beginning of (5) needs attention because the all-history memory
budget starts at phase two. At phase zero,
`w=(3N-3)/4`, outside the core. At phase two, `w=N-3`, also
outside the core when `N>1280`. Thus any H hit has t>=4.

For the other end of (5), exact modular arithmetic gives

    w_(P-2)=(9N+3)/16,
    w_(P-4)=(a64*N+3)/64,
    w_(P-6)=(a256*N+3)/256,
    aq=-3*N^(-1) modulo q.                         (6)

The P-2 value lies outside the core. The P-4 value can lie in the
core only for `a64=9 or41`; its normalized distance from the
corresponding removed center is `3/(64N)<1/4096` for N>192.
It therefore never lies in H under (1). Its antipodes are also
excluded by the centers 55/64 and 23/64. Removing only these small
bands is what resolves the unusable final four-column start.

At P-6, a core hit requires `a256` equal to 41,89,169, or217.
Each lies strictly within the old three-column limiting region.
The separate arithmetic note proves the exact finite-N inequalities:
when `3N>=16S+143` and `m>=9S+24`, each corresponding integer
coordinate belongs to the exact three-column interval under memory
budget S. The three columns finish at `P-3=J-1`, so this late hit
is usable despite not having four columns available.

These are complete terminal cases. No argument assumes that all
full-orbit hits automatically have four usable following columns.

## 4. Exact core containment and memory margins

Use the all-history bound

    S=F(P-6)<5L/3.

It bounds the incoming memory at every candidate phase in (5) that
can lie in H. The budget is valid for P>=10. Smaller P would mean
L=4 or12; the existing signed-packing bound would then give N<=40,
contrary to (1). Thus no short-period exception is omitted.

Writing the exact four-column intervals with denominator128, their
lower and upper numerators are

| Class | Lower numerator | Upper numerator |
| :---: | --- | --- |
| C | 14N+8S+82 | 23N-4S+1 |
| D | 41N+4S+63 | 50N-8S-18 |
| A | 78N+8S+18 | 87N-4S-63 |
| B | 105N+4S-1 | 114N-8S-82 |

Comparing these endpoints with the core, at denominator512, shows
that the entire core is included if

    N>=32S+328 and N>=16S+252.                     (7)

The other six comparisons are weaker than these two. Since S<5L/3,
condition `N>=60L+328` implies (7), `m>=9S+24`, and
`3N>=16S+143`. Thus a hit with `t<=P-8` triggers the exact
four-column theorem; a hit at `t=P-6` triggers the exact
three-column theorem. Either way, all incoming raw paths die
by J-1, even after arbitrary earlier boundary contacts. This proves (1).

## 5. The global large-N consequence

For `N>=2^44`, divide into two exhaustive cases:

* If `L>=N/1024`, the inherited antipodal long-orbit theorem applies.
* If `L<N/1024`, then
  `N-60L>964N/1024>=328`; also `N>1280`. Thus (1) applies.

At the boundary `N=2^44`, the exact margin
`964N/1024-328` is 16561393893048. The union of the two cases
leaves no intermediate length range. Every qualifying odd-root
modulus at or above this cutoff has first-pulse extinction by J-1.

This new global consequence is stronger than the structural
weighted-squareful corollaries recorded separately. Those derivations
remain useful as independent arithmetic facts and a record of the
route explored before the balanced cover was found.

## 6. Reproducibility and review boundary

Run the independent review with the published integer certificate:

```sh
python3 -B scripts/odd-pulse-same-orbit-arithmetic-balanced-review.py \
  --certificate results/odd_pulse_balanced_orbit_cover_certificate.json
```

The report binds the exact supplied certificate, the independent
verifier, this proof review, the terminal arithmetic report, and
the inherited local and long-orbit statements. The graph construction
and all its inequalities are regenerated, not accepted from producer
counts. No new raw history, reference orbit scan, or old test suite
is run. This review does not assert that every smaller qualifying N
has already been checked, or that the auxiliary theorem alone
settles the ordinary reverse-and-add problem.
