# An image-conditioned rank excludes every positive half-block return cycle

## 1. Main result

Every finite cycle of positive half-block growth returns in the selected
base-122 center system is impossible, at every retained width. Edge
lengths may differ and may be arbitrarily large. The exclusion includes
the total block counts divisible by 10 or 110 that escaped earlier
modular filters. It follows from a decreasing integer rank, rather than
a finite search cutoff or a solver UNSAT answer.

This excludes the specific padding U and return relation defined below.
It does not establish termination of every broad or narrow center, rule
out other self-similarity mechanisms, or construct an ordinary Lychrel
number. The earlier verified finite edges remain valid: an edge between
distinct centers need not lie on a cycle.

## 2. Frozen maps, image language, and two useful identities

Let b=122, B=b^n, and retain the source width n, including zero. Set

    h=c+R_n(c)+1-B, z=h+R_n(h),
    Fhat(c,n)=(113B-1-z,n+1), 0<=h<B.

The narrow map F has the same output and additionally requires z>=B.
Let J complement all retained digits, and define

    P=(199,109,129,116), Pbar=242-P,
    U(C)=P[J(C)],       U^2(C)=(P Pbar)[C].          (1)

Padding specifies exterior pair sums and the literal retained center.
Exterior digit splits can change after a map. All return equalities are
radial equalities including the actual middle digit at odd width.

The [recurrent-center theorem](base122-recurrent-centers.md) gives

    F(U(C))=U(Fhat(C)) whenever Fhat(C) exists.      (2)

Every outer map in (2) is narrow, hence agrees with Fhat. The
[exact image theorem](base122-center-images.md) defines L by

    C in L iff U^k(C) is an actual Fhat image,
    for every specified k>=1.                      (3)

The image recognizer retains central closure, not just exterior carries.
Its residual start frontier is

    I_r={(alpha,beta,a,c,r+alpha-beta): all four bits}, r=9.

The frozen exact frontier law and inverse complement symmetry are

    I_9 --P--> I_112,
    K(alpha,beta,a,c,p)=(1-alpha,1-beta,1-a,1-c,121-p),
    K(I_112)=I_9.                                  (4)

Complementing every remaining radial pair and its middle digit preserves
inverse paths and central acceptance under K. Since U reads P and then
the complemented center, (4) proves the new useful equivalence

    U(C) in L iff C in L.                          (5)

Induction gives the same equivalence for every positive power of U.
Also, every actual broad output belongs to L: if Y=Fhat(X), equation
(2) supplies an actual preimage U(X) for U(Y), so (3) gives Y in L.
Consequently every broad orbit enters L after one map, and L is forward
invariant on defined maps. These conclusions hold at width zero too.

## 3. Complete backward prefix rigidity on L

For the uncomplemented double-addition map, a forward carry state is
q=(a,d,e,f,k). For an input pair s and inward bits A,D,E,F, calculate

    u=s+a-122A, v=s+D-122d,
    low=u+v+e-122E, high=u+v+F-122f.

All four quantities must be digits. The autonomous complemented map
emits 242-low-k and continues with (A,D,E,F,high). Its broad exterior
roots are (1,1,0,f,9+f), f=0,1.

Enumerate all forward paths whose first four output pairs are P. At
each layer, retain the entire source prefix and carry history. Then
run the exact residual image recognizer on each source prefix. An empty
image frontier excludes every finite completion of that prefix.

| Output depth | Forward paths | Source words | Paths with nonempty L frontier | Such source words |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 2 | 4 | 2 |
| 2 | 8 | 4 | 2 | 1 |
| 3 | 16 | 8 | 2 | 1 |
| 4 | 32 | 16 | 2 | 1 |

The complete first two source symbols can only be

    (138,171), (138,231), (199,49), (199,109).

Only (199,109) has a nonempty L frontier. Its next possible symbols
are 129 and 189; only 129 survives. The final possibilities are 55
and 116; only 116 survives. Thus the sole L-compatible source prefix
is P itself. Its two complete terminal states are

    (0,0,1,0,111), (0,0,1,1,112),                  (6)

both from the narrow exterior root. These are exactly the states in
the half-block intertwiner (2). If an actual source has width at least
eight, lies in L, and maps to U(C), it therefore has the form U(D).
Actual central closure in (6), followed by complement conjugacy, gives
Fhat(D)=C. Equation (5) then gives D in L.

### An algebraic explanation of the rejected prefixes

The small frontier calculation has a direct scalar explanation. For
1<=r<=120, take q in I_r. An inverse column with new second carries
A,B and input radial symbol s has high output digit

    v=r-123 beta+122 A+B.

Digit legality forces A=beta. Hence v=r-beta+B, and the next pending
digit is r'+A-B, where r'=242-s-r. If r' lies outside [-1,122], no
choice can make that pending digit legal. If 1<=r'<=120, the exact
next frontier is I_r'. To see that every target (A,B,D,E,r'+A-B)
occurs, choose current beta=A and c=D. Put H=r+121A and choose
a=(H-E) modulo two; either current alpha is allowed. The two first
digits are (H-E+a)/2 and (H+E-a)/2, both in 0..121, and the source
pair sum is (H-E-a)/2+122D, in 0..242. All target carries occur.

The retained offsets are

    9 --199--> 34 --109--> 99 --129--> 14 --116--> 112.

The rejected alternatives give offsets -24, -84, 159, -46, 173,
respectively. Each lies outside [-1,122]. This explains why the image
condition eliminates the apparent backward alternatives. The complete
finite column enumeration independently checks this argument.

## 4. The width-seven central boundary cannot be skipped

If Fhat(X) has four pairs but X has only seven digits, the fourth input
pair does not exist. The preceding four-pair argument alone would leave
a boundary gap. Exhaustive exact inversion of the target P, with both
carry rows closed at the source's middle digit, gives exactly four
radial sources:

| Source pairs | Middle digit | In L |
| --- | ---: | --- |
| (138,171,6) | 89 | no |
| (138,171,67) | 28 | no |
| (199,49,7) | 28 | no |
| (199,49,67) | 89 | no |

Their L frontiers are already empty after the three pairs. The
certificate stores all inverse layers, all four sources, and their
literal output arithmetic. No width-seven enumeration over arbitrary
centers is needed.

There is a second central check. The first three rows of Section 3
would force an L source's first three pairs to be (199,109,129).
The remaining forward state is (1,0,0,f,14+f). For source middle digit
m, its first inner digit is h=2m+1 and its second sum is z=4m+2.
The last complemented output pair would be

    242-(14+f)-(z-122f)=226-4m+121f.

Making this equal to 116 requires 4m=110+121f. Neither right side
is divisible by four for f=0,1. The validator also replays all 122
literal middle digits. Widths below seven cannot output four pairs.

Combining the full-prefix and boundary arguments proves the exact law

    X in L and Fhat(X)=U(C)
      => X=U(D), D in L, Fhat(D)=C,
         width(D)=width(C)-1.                     (7)

Equality in (7) has the radial exterior and literal-center convention
of (1). In particular, a putative empty C is impossible. The L
hypothesis is essential: every source in the table is a real example
whose padding depth increases from zero to one outside L.

## 5. A nonincreasing integer rank along actual broad maps

Define

    nu(C)=max{r>=0: C has the form U^r(D)}.

Operationally, repeatedly strip P and complement the remaining center.
Equivalently, test alternating four-pair prefixes P,Pbar,P,Pbar,... .
This rank depends only on the radial word, and

    0<=nu(C)<=floor(width(C)/8),
    nu(U^k(C))=k+nu(C).                            (8)

Suppose X is in L and Y=Fhat(X). If nu(Y)=r>0, apply (7) to strip
one U from both sides. The resulting source is again in L by (5).
Repeat r times. The source therefore has at least r padding blocks:

    nu(Fhat(X))<=nu(X), X in L.                    (9)

The argument includes every central parity and the width-seven case.
It is not a limit statement and does not assume a periodic orbit.
The rank can decrease: starting at U(empty), its first six states have
ranks 1,1,1,1,1,0. This exact trace is retained in the certificate.

For an arbitrary finite broad seed of initial width n, the first output
is in L. Every positive-time term therefore has rank at most
floor((n+1)/8). A fixed finite orbit cannot accumulate arbitrarily many
leading U blocks as time advances. This still permits an infinite orbit
of bounded rank, including one whose rank is always zero.

## 6. Every positive return edge spends its block count

A positive half-block return edge is

    Fhat^(8k)(C)=U^k(D), k>=1,                    (10)

with every intermediate domain defined, including the actual middle
digit in its radial equality. The normalized source and target have
equal retained width because each map adds one digit and U adds eight.

If C lies in L, every intermediate state lies in L. Applying (9)
through all 8k maps and then (8) gives

    nu(D)+k <= nu(C).                             (11)

Thus a path of positive return edges starting in L has total block
count at most nu(C), hence at most floor(width(C)/8). This is stronger
than excluding only self-returns. In particular an L-source k-block
edge requires width(C)>=8k. It does not exclude open finite edges
between distinct centers when enough padding is present initially.

Every vertex on a finite cycle of (10) lies in L, by its incoming
edge and (3): U^k(D) is an actual Fhat image. Sum (11) around the cycle.
The ranks cancel, leaving sum(k)<=0, contrary to every k>=1. Therefore
there are no such cycles at any width or positive block count.

No modular residue is used. The earlier exceptional total counts
divisible by 10 or 110 are included automatically. The proof also covers
mixed block counts and arbitrarily many edges. It concerns the selected
U; it does not classify all possible finite-state encodings or growing
structures for reverse-and-add.

The [earlier width-twelve open edge](base122-center-search.md) has source
outside L and enters P after its first map. Its validity is consistent
with this theorem. The new image-filtered search records open edges
whose source has positive rank and whose normalized target has lower
rank. Neither kind is an infinite construction.

## 7. Exploration that led to the rank

A direct forward refinement intersected broad source and output prefixes
with the L recognizer. At depth one it generated 454 labelled arcs on
124 vertices, retaining 106 vertices with an infinite projected path
and 404 labelled arcs. At depth two the corresponding counts were
49,448, 13,139, 9,582, and 36,092. These live sets include predecessors
of cyclic components; they are not SCC sizes. The third layer was
interrupted before completion. This approach did not give a small
recurrent quotient and no claim depends on its incomplete layer.

The useful change was to fix the target prefix P and examine its complete
backward interface, while retaining exact L source compatibility. Only
32 four-column forward paths are involved, and the image condition
removes every source prefix except P. The width-seven closure check
then turns that finite interface into an all-width backward law.

The scalar frontier calculation in Section 3 was derived after the
complete enumeration and explains all rejected alternatives. The proof
uses the exact image language, not an assertion that every nonempty
exterior frontier has a realizable center. Rejected empty frontiers
exclude every completion; retained sources are handled with actual
central closure in (7).

## 8. Verification and preservation

```sh
python3 scripts/certify_base122_padding_rank.py
python3 scripts/validate_base122_padding_rank.py
python3 -m unittest tests.test_base122_padding_rank -v
```

The producer uses the frozen forward transition function and its exact
inverse recognizer. The checker enumerates sixteen Boolean forward
carry choices and uses the independent frozen inverse implementation,
which enumerates literal high output digits. It reconstructs all
prefix paths, every retained image frontier, and all four closed boundary
preimages. Literal controls test U-membership equivalence through three
padding blocks on every radial center through width three, verify that
every defined output belongs to L, and check rank monotonicity on each
accepted source. These bounded controls support the implementation;
Sections 2--6 prove the all-width implications.

The frozen predecessor is `results/twisted_checkpoint_verification.json`,
SHA-256 `83b132e6af0fcdf259f4bfb4500fb5f7ab0198a1486ae650afd2a4094440fdb3`.
All 3,214 non-overview bindings are preserved. This package creates only
new files and binds its frozen mathematical premises, source, validator,
tests, and derivation. It does not rerun the old complete DFA, old census,
or full repository test suite; those frozen verified artifacts are
preserved. No ordinary Lychrel existence or universal termination claim
is added.
