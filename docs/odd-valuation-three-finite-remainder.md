# Removing the finite remainder from the valuation-three four-row theorem

## 1. Result and scope

Let b=2m+1 be stationary-positive with exactly one critical site, and
suppose v2(b+5)=3. Let S be the primitive stationary radial root word
and P1 its length-one critical interval word. The finite-band certificate
in this note reduces all possible complete fourth predecessors of P1 in

    25<=m<=786425, m=1 modulo 8,

to the single parameter

    m=112345, b=224691, N=4m+9=449389.

All other parameters in this band satisfying the hypotheses have
Pre^4(P1)=empty. The [frozen unbounded theorem](odd-valuation-three-four-row-cutoff.md)
proves emptiness for every m>=786433 in the same residue class. These
domains are adjacent; the smaller m=1,9,17 do not satisfy the hypotheses.
Thus base224691 is the only remaining possible exception in the entire
one-critical valuation-three class. Its full-root reachability is handled
separately by an explicit witness package, not inferred from the reset
superset calculation here.

The relation is the complete L-pair necessary relation with both exterior
roots and unrestricted terminal carries. This product never asserts that
an arbitrary incoming reset stack is reachable from those roots. It uses
the reset set as a superset and checks every possible continuation.

The tempting stronger conclusion, Pre^4(P1)=empty in every such base,
was the initial exploration target. The exceptional surviving parameter
prevents that conclusion from this product. A first durable production
attempt completed all32 residue products but failed its final assertion
that every stopping-root base was disqualified. That failed assertion
prompted the explicit prefix-reachability investigation; it is retained
here as part of the research record.

The result concerns auxiliary Q. It neither resolves all odd valuations
nor proves arbitrary auxiliary termination or an ordinary reverse-and-add
Lychrel construction. No universal temporal bound or all-width growth
coefficient is asserted by this finite classification alone.

## 2. Why a fixed early itinerary is insufficient

The frozen proof starts at relative boundary -3 and follows the explicit
reference through boundary 19. Its early B/C itinerary is available
already for m>=393215, but its final normalized frontier identities hold
uniformly only in the certified domain m>=786433. Extrapolating those
identities into smaller parameters would be invalid.

An exact exploratory product on 393217<=m<=786425 retained only 22
integer parameters at boundary 19. Twenty consecutive values
m=786233,786241,...,786385 died at boundary 20. The remaining values
m=785097 and786393 died at boundaries 40 and29 respectively. Both
have 3 dividing N=4m+9, so neither can belong to a root containing a
critical site. This suggested a half-threshold improvement but did not
cover smaller parameters. The final product below follows the reference
adaptively and covers the entire omitted domain at once. The exploratory
22-parameter observation is not used as an input to the final proof.

## 3. Incoming reset, changing reference, and exact columns

The [frozen reset argument](odd-valuation-three-local-windows.md),
Section 2, gives the full depth-four incoming superset at boundary -3,
after orienting the unique critical site as A:

    reference=(c,d,k)=(0,0,(m-9)/8),
    each raw row=(0,0,e,f,(m-9)/8-e+f),
    e=1 in the first three rows; outer e and all four f bits are free.

There are 32 stacks. The argument requires m>=25; the smaller values
are checked separately in Section 6. Write r=k+d-c. For a candidate
next high carry D in {0,1}, the stationary recurrence is

    c'=d,
    k'=b*(1+d)-2k-1+c-2D,
    r'=k'+D-d,
    stationary output=r+r'.

Every legal ordinary successor is retained. The ordinary pending ranges
are 0<=k'<=m when D=0 and m<=k'<=2m when D=1. These ranges include
boundary cases; impossible ordinary branches are removed only by the
full raw stationary column equations. A positive root is entirely
ordinary, so a branch with no ordinary successor cannot be the reference
of a root satisfying the hypotheses.

For P1, only the critical-boundary height at phase zero is -1. Thus
the output at column j is

    y_j=r_j+r_(j+1)-m*(1_(j=0)+1_(j+1=0)).

Each of four inverse rows uses all sixteen target carry choices. With
source (a,d,e,f,p), target bits (A,D,E,F), and required output y,

    2x=y-p-a-D-e+b*(A+d+E),
    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf.

The input x is integral and in [0,2b-2]; each of p,u,v,low,p' is a
digit in [0,b-1]. The input of one row becomes the required output of
the next. Terminal carries remain unrestricted throughout.

## 4. Why the stopping boundaries are sound

The computation stops a path when its reference first reaches either

    A(k=1) or D(k=2m-1).

The former is the exterior stationary root. The latter is its image
under complementation. The critical site may originally be A or D;
after orienting it as A, one of these is the actual end of the complete
root word. Stopping at both is conservative: a surviving stack at the
other orientation's root is retained for a separate qualification check.
Continuing past a possible actual root and then proving emptiness would
not prove complete predecessor emptiness.

The complete frontier reaching either root is saved, not discarded.
Each resulting integer base is checked against the literal modular root
orbit in Section 6; qualifying survivors are retained as exceptions. These are reset-superset survivors, not full-root
predecessor witnesses.

At any positive phase, a further critical state A(k=m) or D(k=m) also
stops the branch. If it is a different critical site before the root,
the base is outside the one-critical hypothesis. If it is a return to
the original critical state before either root, the deterministic
ordinary reference has completed a cycle containing neither possible
root, so it cannot be the desired root cycle. No qualifying complete
root path is discarded by this rule. The stops are recorded explicitly.

An exploratory version stopped only at A(k=1). That was insufficient
for an original critical D orientation. It was corrected before the
durable certificate was produced; the earlier exploratory run is not
evidence for the theorem.

## 5. Finite symbolic coverage and reconstruction

The exact split is

    m=256*u+r, r=1,9,...,249,
    ceil((25-r)/256)<=u<=floor((786425-r)/256), u>=0.

All affine expressions have integral coefficients on each residue. Every
column inequality intersects a closed integer parameter interval. An odd
slope before division by two raises an assertion instead of silently
discarding a parameter parity. All rows, reference branches, and exact
domains are retained. Equal affine states merge only overlapping or
adjacent intervals. On singleton domains, affine coordinates are
canonicalized to their exact constant values, which merges only equal
specialized states.

Inductively each complete layer contains every legal continuation from
the incoming reset superset that has not reached a recorded stopping
boundary. The remaining frontier empties within relative boundary 64 in
every residue. This is a finite parameter proof, not a sample of bases.
The unbounded complementary domain is supplied by the frozen theorem.

The compact certificate records the exact state/domain counts and a
canonical SHA256 digest of every complete layer, plus every terminal
stack reaching a stopping root. For the layer digest, sort the map by
the tuple (reference, stack); serialize the list of [reference, stack,
domains] using JSON separators `(',', ':')`; hash its UTF-8 encoding.
Domain unions are sorted. Hashes are comparison commitments, not a
mathematical shortcut: an independent checker must reconstruct every
complete layer from separate column equations and compare these digests,
all stopping records, and the arithmetic qualification checks. The
producer alone does not assert an independent review has occurred.

## 6. Tiny exceptional root orbits

For N=4m+9 the root coordinate is w=2m+7 and the ordinary dynamics
is w -> -2w modulo N. Trap coordinates are m+2 and3m+7; critical
coordinates are m+3 and3m+6. The certificate saves every coordinate
of each small orbit, so its positivity and critical count can be checked
without relying on a historical base census.

For m=1 (base 3) and m=17 (base 35), the root orbit encounters a
trap. For m=9 (base 19), the root orbit is 25,40,10 modulo45 and
contains no critical site. Hence none satisfies the one-critical
stationary-positive hypothesis.

The adaptive calculation has exactly four stopping-root parameters:

| m | Base | Relative stopping boundary | Root kind | Terminal stacks | Qualification |
| --- | --- | --- | --- | --- | --- |
| 25 | 51 | 9 | A | 344 | Positive, but two critical sites |
| 217 | 435 | 12 | D | 256 | Root orbit encounters traps |
| 7633 | 15267 | 21 | A | 5824 | Root orbit encounters a trap |
| 112345 | 224691 | 21 | A | 448 | Positive with exactly one critical site |

For m=25, the orbit has length36 and critical indices9,27. For m=217,
the orbit has length876 and trap indices178,616. For m=7633, it has
length4362 and trap index3427. These three parameters are outside the
theorem's hypotheses. For m=112345, the orbit has length74154,
no trap, and one critical site at index74133. Its full root returns
21 columns after that critical site. This last parameter must be kept.

The complete machine-readable orbits are saved in the
`stopping_root_controls` field of the certificate. They check
qualification only; even448 surviving terminal stacks do not by
themselves establish a complete predecessor from the exterior roots.

## 7. Preservation and reproducibility

The frozen baseline is
`results/valuation_three_uniform_checkpoint_verification.json`, SHA256
`29bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee`.
All 2300 direct bindings across 2292 distinct non-overview paths are
checked before and after production. No historical producer or inherited
test suite is rerun, and no inherited non-overview file is edited.

```sh
python3 -B scripts/certify_odd_valuation_three_finite_remainder.py --workers 2
```

The [producer](../scripts/certify_odd_valuation_three_finite_remainder.py)
and [certificate](../results/odd_valuation_three_finite_remainder_certificate.json)
make the finite calculation reproducible. This is an exact
computer-assisted argument with explicit reset, stopping, and scope
proofs; it is not a proof-assistant formalization.
