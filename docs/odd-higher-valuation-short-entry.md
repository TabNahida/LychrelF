# A shorter-than-stationary source and exact growth bound in base 3507

## 1. Result

For the retained-width auxiliary map in base b=3507,

    v=c+R_n(c), Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n,

let S be the primitive stationary radial root word. It has L=696 pairs,
one critical site at phase 681, and v2(b+5)=3. The minimum initial
retained width from which S can ever occur is exactly

    1391=2L-1.

A complete finite source at that width first enters S at time four.
Thus the valuation-two threshold 2L does not extend unchanged to
valuation three. For every initial width n and every defined iterate,
outside S-depth d>=1 satisfies

    n>=1391+1388(d-1)=(2L-1)+(2L-4)(d-1).             (1)

First entry, conditional on any entry, takes at most four maps at every
width. S cannot be lost and then recovered. No compatible finite cycle
of positive S-block growth returns exists, including mixed block counts.
The entry bound and the minimum initial width are both attained by the
new literal source. Optimality of the depth coefficient is not asserted.

This is a base-specific theorem about Q, with its explicit width and
leading-zero convention. It does not establish a bound for every
valuation-three base, termination of arbitrary Q trajectories, or a new
ordinary reverse-and-add Lychrel construction.

## 2. Frozen full-prefix exclusions and their stronger consequence

The [previous higher-valuation theorem](odd-higher-valuation-entries.md)
independently certifies the complete necessary predecessor exclusions

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^4(P1)=empty.  (2)

Here P1,P2,P3 are all nonstationary interval intermediates. Both exterior
roots and every terminal carry are allowed in Pre. These calculations
are frozen; the new work checks their evidence bindings without rerunning
the old complete products.

Although the earlier theorem stated an avoiding-chain conclusion, its
premises (2) have no avoidance restriction. In any complete chain

    W5 -> W4 -> W3 -> W2 -> W1 -> S,

the interval theorem forces W1 in {S,P1,P2,P3}. Each nonstationary
choice has a forbidden predecessor in (2), by taking the required final
incoming edges. Hence W1=S. This unrestricted five-edge conclusion gives
conditional entry within four maps at width at least 2L. Prepending
stationary self-edges to a first recovery after departure shows that
S cannot be lost and later recovered. Actual widths after an S
occurrence supply all L pairs, so the necessary exclusion applies.

## 3. Exactly one possible first-entry horizon from width 2L-1

Let X have width 1391. Its first image Y has width 1392. The frozen
reflection embedding replaces X's middle digit z by pair sum 2z and
reflects both carry pairs, giving a complete necessary edge X*->Y.
The conditional entry bound from Y leaves horizons one through five
from X.

Horizons one and two are excluded by the universal short-boundary lemma
in [the interval-center theorem](odd-interval-centers.md). The fifth
horizon is excluded by the unrestricted five-edge conclusion, which
would force S already at the preceding time.

At horizon three write X*->Y->Z->S. The interval word Z has a twofold
predecessor, so (2) excludes P2; Z must be P1 or P3. The terminal parity
identity for every complete path into either word is

    a_L+d_L=m*ell=1 modulo two, m=1753, ell in {1,3}.

But the actual source Y has exactly 2L digits, so its empty center
requires a_L=d_L. This contradiction excludes horizon three. Therefore
every width-1391 source which ever acquires S first does so at time
four, when its width is 1395.

At horizon four the surviving penultimate interval is P1. Its source
now has width 2L+1, with one center digit. Empty-center closure no
longer applies. The following complete finite calculation and literal
witness show that this difference is essential, rather than a weakness
of the parity argument.

## 4. Complete finite-center language and the lower-width exclusion

At width 1395=2L+3, construct the complete radial target language

    S, x, z; 0<=x<=2b-2, 0<=z<b.

There are 24594591 target radial words. Pull this entire language back
through actual Q maps at source widths 1394,1393,1392,1391,1390.
Each pullback retains every pair sum, every carry choice, and exact
central closure. The width-1391 source language is nonempty, whereas
the width-1390 source language is empty. The certificate saves every
canonical DAG node and all six language roots, not just the two
emptiness flags.

If a width-1390 source ever reached S, its first image at width 1391
would, by Section 3, first reach S exactly four maps later. This would
give a five-map predecessor of the complete width-1395 target language,
contradicting the empty width-1390 pullback. Every still shorter source
must cross width 1390 because defined Q maps increase width by one.
Consequently no source with n<1391 ever acquires S.

The lower-bound argument is not a bounded-time extrapolation: the
unrestricted prefix theorem reduces every possible later entry to the
specific complete finite-center language just exhausted. The certificate
also retains the separate empty horizons one, two, and three from
width 1391 as controls on the parity argument.

## 5. A literal minimum-width source

Select the lexicographically first accepted radial source from the
nonempty width-1391 language. It has 695 pair sums and middle digit
206. Write those sums as x_0,...,x_694 and set

    low_j=max(0,x_j-(b-1)), high_j=x_j-low_j.

The least-significant-digit-first source is

    [low_0,...,low_694,206,high_694,...,high_0].

Its first pair sum is 1751, so its most significant digit is 1751 and
its initial width is also its canonical digit length. The certificate
contains the full radial source and all five literal digit states.
All four Q maps are evaluated with arbitrary-precision integer
arithmetic. The independent review must instead replay every digit
addition and compare every saved emitted digit.

The stationary-prefix flags are exactly

    [false,false,false,false,true].

The literal center relative to the complete L-pair prefix is empty at
time one, then [871], [3486,1], and [3468,3468,1] at times two through
four. At time zero there are only L-1 pairs and the middle digit 206;
it is not described as a full S prefix with a negative-length center.

The exploratory extraction used the opposite legal splitting
low_j=min(x_j,b-1). That source had a retained leading zero. Changing
the splitting preserves every opposite-digit sum, hence preserves the
entire first addition and all subsequent maps. The final witness uses
the nonzero leading digit above to make the exact minimum width visible
without relying on an initial leading zero.

## 6. All-width growth and compatible returns

Choose any defined iterate of depth d>=1 from initial width n. Section 4
gives n>=1391. The first S occurrence is at j<=4: this follows from
Section 3 at width 1391 and from the full-prefix result at all greater
widths. No recovery ensures that S persists until the selected iterate.
The exact stationary padding identity permits following the actual
residual center throughout that interval. Strip S at first entry; its
residual initial width is

    n'=n+j-1392<=n-1388<n.

For d>=2 the residual ends with depth at least d-1. Strong induction
on n gives n'>=1391+1388(d-2), proving (1). The d=1 case is the
minimum-width theorem. This includes time zero and empty centers and
uses no lifetime bound for arbitrary short residual trajectories.

A compatible finite cycle of positive S-block growth returns can repeat
under the exact padding identity and create unbounded S-depth from a
fixed initial width. Equation (1) excludes such a cycle. Nonstationary
infinite trajectories remain a separate question.

## 7. Evidence, exploratory failures, and preservation

The first exploratory short-source calculation found horizon three
empty but horizon four nonempty. A horizon-five target also had
nonempty predecessors: that is consistent with entry at four followed
by persistence, and does not refute the first-entry bound. This is why
an exact-time S occurrence must not be called a first entry without
checking all earlier times.

The new certificate producer reuses the frozen explicit-postorder
subset construction, avoiding the recursion limits already documented
in the preceding continuation. Its finite targets include every
unrestricted center alternative. No sampling of seeds supplies the
empty-language conclusion.

```sh
python3 -B scripts/certify_odd_higher_valuation_short_entry.py
python3 -B scripts/validate_odd_higher_valuation_short_entry.py
```

The predecessor is results/complete_pulse_checkpoint_verification.json,
SHA-256 25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5.
Its 2242 direct non-overview bindings across 2229 distinct paths remain
unchanged. Only new files are created by this package. The separate
review and continuation audit record completed independent verification;
this authored note does not turn a pending checker into evidence.
