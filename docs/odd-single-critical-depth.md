# A uniform depth-three entry bound at one valuation-two critical site

## 1. Statement and exact scope

Let b=2m+1>=51 be stationary-positive for the retained-width auxiliary map

    v=c+R_n(c),     Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Let S be its stationary radial root word, with L pairs. Assume its root
cycle has exactly one critical site and v2(b+5)=2, equivalently m=3 mod4.
Write Pre for the complete necessary length-L inverse-prefix relation,
with every first and second carry switch and every terminal carry allowed.
Let P1,P2 be the nonstationary interval words of lengths one and two from
the [frozen interval theorem](odd-interval-pulses.md). Then

    Pre^2(P2) is empty,       Pre^3(P1) is empty.                 (1)

Consequently the fourth avoiding prefix language is empty. For an actual
source with retained width n>=2L, **if S is ever reached, its first entry
time is at most three**. An orbit that never enters S is allowed. This
does not assert that every Q orbit enters S or terminates, and it does not
establish an ordinary reverse-and-add Lychrel number.

The bound is attained in infinitely many bases. The frozen
[late-critical construction](odd-late-critical.md) gives actual first
entry at time three in every stationary-positive b=3*2^k-1, k>=4.
Its subfamily k=360r+9, r>=0, is stationary-positive, has exactly one
critical site, and satisfies the valuation hypothesis here. Thus (1)
supplies a sharp conditional bound on that infinite subfamily.

The theorem excludes two critical sites and other valuations. Its uniform
part has no base, period, or parameter cutoff. The explicit assumption
b>=51 is retained; this note does not optimize small-base exclusions.

## 2. Reducing the temporal question to two local products

The interval theorem says that a complete chain W2 -> W1 -> S can have
only W1 in {S,P1,P2} under the present hypotheses. In a first-entry chain
W1 cannot equal S. A fourth avoiding chain ending in P2 would supply a
twofold predecessor of P2 by deleting its outermost row, contradicting
the first part of (1). One ending in P1 contradicts the second part.
This argument covers all intermediate words and carry choices, not just
the canonical third word used in the constructive example.

An actual Q map increases retained width by one. Once the initial width
is at least 2L, each map supplies the full necessary L-pair raw prefix
relation. If first entry occurred after time three, its last four maps
would be a forbidden fourth avoiding chain. Centers impose additional
conditions and cannot create a raw prefix chain excluded by (1).

## 3. Resetting an arbitrary inverse stack before the unique critical site

Use reference state (c,d,1-c,1-d,k), normalized value r=k+d-c, and
arbitrary inverse state (a,d_*,e,f,p), normalized value rho=p+e-f.
Let i be the unique critical phase. For critical A the equal reference
state at phase i-2 is D with

    r=k=(7m+3)/4;                                           (2)

for critical D it is the complemented A state with r=k=(m-3)/4.
These follow from the interval theorem's backward run with nu=2.
Neither state is the root A(k=1), an endpoint, or a critical site for
m>=25. In particular i-2 is a strictly internal boundary.

Before this boundary, the reference states all satisfy the noncritical
source and target ranges in [the noncritical invariant](odd-noncritical-growth.md),
Sections 2-4. Indeed no critical state has yet occurred. Endpoints A0
and D(2m) require a critical predecessor, so neither can occur either.
The optional-loop coordinates are absent from every root cycle by the
frozen stationary classification. The local invariant applies edge by
edge to this prefix: its proof requires the indicated source and target
ranges, not a noncritical continuation around the remainder of the cycle.

At each reference position define the two-symbol alphabet

    T_j={S_j, S_j+(2d_j-1)m}.

The frozen invariant has two persistent modes. Reading S from a Q root
keeps an inverse row unchanged: first carries (c,d), rho=r, and emitted
input in T. Reading T can introduce a changed mode, but that mode never
returns to unchanged. At an equal reference state the changed mode is
possible only at A(k=m-1) or D(k=m+1).

Neither boundary (2) is one of those landmarks. In the A-critical case,
(7m+3)/4=m+1 would require m=1/3; in the D-critical case,
(m-3)/4=m-1 also requires m=1/3. Thus an inverse row reading T and
reaching this boundary must have read S at every earlier position and
must itself be unchanged there.

Now take an arbitrary depth-d inverse stack of P1 or P2. Both required
words equal S before phase i-2. The first row is unchanged and emits T.
The second row reads that T word, so the equal-boundary argument forces
the word emitted by the first row to have been S, and makes the second
row unchanged and its emitted word a T word. Repeating proves that
every row is unchanged at i-2, while every row except the outermost has
emitted S throughout the earlier prefix. This is a local induction on
the rows; no assumption about their later critical behavior is used.

There is a further second-carry constraint. An unchanged row reading S
has E=f on each edge, by the identity

    rho+rho'=y+(b+1)(E-f).                                (3)

Its emitted input is exactly

    x=S_j+m*(f-(1-d_j)).                                 (4)

Hence x=S_j forces f=1-d_j. Every nonoutermost row has emitted S on the
preceding edge, so its current e equals 1-c. The outermost row has no
such requirement. All current f values may be freely overapproximated.
For critical A the boundary first carries are (1,1), and every depth-d
stack is therefore contained in the following set of 2^(d+1) stacks:

    each row: (1,1,e,f,(7m+3)/4-e+f);
    e=0 except in the outermost row; every remaining bit is free. (5)

There are eight stacks for d=2 and sixteen for d=3. This is an
overapproximation, which is the appropriate direction for proving
emptiness. Complement all digits and carries for critical D. The
single-critical hypothesis is essential to this reset argument: an
earlier critical pulse in a two-critical cycle has not been controlled.

## 4. Exhausting the short critical window over unbounded parameters

Starting with (2), the reference recurrence

    k'=b*(1+d)-2k-1+c-2d',        r'=k'+d'-d

gives this critical-A window. The D window is its complement.

| Phase relative to i | -2 | -1 | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Class | D | C | A | A | B | C | B | C |
| r | (7m+3)/4 | (m-1)/2 | m | 0 | 2m-1 | 4 | 2m-10 | 22 |
| P1 height | 0 | 0 | -1 | 0 | 0 | 0 | 0 | 0 |
| P2 height | 0 | 1 | -1 | 0 | 0 | 0 | 0 | 0 |

Every indicated reference is legal for m>=25. None of the states at
phases 1 through 5 is the root A(k=1); their complemented states are
also not that root. Thus these seven columns occur before the complete
root word ends. The required output at column j is

    y_j=r_j+r_(j+1)+m*(h_j+h_(j+1)).                    (6)

For source (a,d_*,e,f,p) and target carries (A,D,E,F), the producer solves

    2x=y-p-a-D-e+b*(A+d_*+E),
    u=x+a-bA,       v=x+D-b*d_*,
    low=u+v+e-bE,   p'=u+v+F-bf.                       (7)

Every bit choice is enumerated. It imposes 0<=x<=2b-2 and legality of
p,u,v,low,p' as digits. Rows are composed using each inner row's input
as the next row's output. No alignment or terminal closure is imposed.

Write m=64t+r for each r=3,7,...,63 and all integers t with m>=25.
Every pending digit is affine in t. Each inequality intersects an exact
integer interval for t; infinite upper endpoints are allowed. Division
by two is accepted only with even slope, and an odd constant rejects
that carry case. An odd slope raises an error rather than silently
discarding a possible parity class. All 32 complete computations satisfy
this guard. Identical affine stacks have their overlapping or adjacent
integer domains merged. No t values are sampled for the proof.

For every residue the state-domain counts, including the initial layer,
are exactly

    Pre^2(P2): 8,16,20,20,16,28,24,0;
    Pre^3(P1): 16,64,24,56,64,32,32,0.                   (8)

Both overapproximations are empty on reaching phase i+5. Together with
the reset lemma and the interval classification, this proves (1).

The independent checker reconstructs reference values by their recurrence,
and reconstructs each edge by the first-digit sum and difference:

    u+v=y-p-e+bE,        u-v=a-D+b*(d_*-A).

It uses rational arithmetic for division and separate exact interval
intersection and union code, imports no producer arithmetic, and compares
every saved affine stack and domain. The mathematical reset and temporal
arguments above are written proofs, not proof-assistant formalizations.

## 5. Whole-root controls and the canonical third word

Separate controls start every inverse row at both actual Q roots and
retain all raw carry choices from phase zero. They cover every positive
single-critical valuation-two base through 2001:

    447,735,767,1007,1047,1511,1535,1671,1695,1911,

and the larger dyadic bases 3071 and 49151. All twelve independently
rebuilt twofold P2 and threefold P1 products first become empty at i+5.
These are controls on the implementation and incoming-state argument;
the finite census does not replace the unbounded proof.

A separate, simpler obstruction explains why the frozen canonical third
word U itself cannot be extended by one predecessor. This holds for
every stationary-positive b=3*2^k-1, k>=3, even without a single-critical
assumption. In the critical-A model, its first five changed local symbols
are, at phases -2 through 2,

    (11m-1)/4, (9m+1)/4, (11m-1)/4, (9m+1)/4, (m+1)/4. (9)

These follow by substituting the canonical outer carries into (7).
For any inverse row rho lies in [-1,b]. Equation (3) determines its
successive residues modulo b+1. Every residue has a unique representative
in this range except the class represented by -1 and b. Before U first
differs from S, the reference values lie in [0,2m], so the inverse
normalized values are forced to equal them, regardless of earlier
critical sites. Applying (9) forces the following unique values:

    rho_-2=(7m+3)/4, rho_-1=m-1, rho_0=5(m+1)/4,
    rho_1=3(m-1)/2, rho_2=(3m+7)/4.                    (10)

All are in [0,2m] for m>=11. At phase 2 any pending digit is at least
rho_2-1=(3m+3)/4, while the required output is only (m+1)/4. Since
output=low+pending and low>=0, the next edge is impossible. For odd k
the complemented model instead has rho_2=(5m-7)/4, so its maximum output
is rho_2+1+2m=(13m-3)/4, below the required (15m-1)/4. Both gaps are
(m+1)/2. Finite full-root scouts at k=8,9,10,14 agreed: U's predecessor
product first becomes empty at i+3, two phases before the general products.

This elementary argument concerns the prescribed U only. It cannot by
itself exclude other third words or prove a general entry-time bound;
Sections 2-4 provide the missing complete-language argument in the
single-critical valuation-two class.

## 6. Failed extensions and corrections retained for future work

The short local obstruction does not extend unchanged to higher nu.
For nu=3, length-one pulses already admit depth-three local stacks through
phase i+5. One explicit witness uses b=51,m=25, beginning at phase i-3.
Its reference normalized values and required outputs are

    reference: 2,45,12,25,0,49,4,40,22;
    output:    47,57,12,0,49,53,44,62.

It begins with stack

    ((0,0,1,1,2),(0,0,1,1,2),(0,0,0,0,2))

and reaches

    ((0,0,0,0,22),(1,1,0,0,6),(0,1,0,0,11)).

All nine stacks and all 24 raw row-columns are saved and independently
replayed in the certificate's `broader_valuation_local_survivor`. The
complete local layer sizes are 16,64,144,40,72,48,48,48,192. This is a
local survivor from the reset-shaped boundary, not a claim of complete
root reachability or a counterexample to some later obstruction. Base
51 has two critical sites, so it also lies outside this theorem's q=1
scope. The witness suffices to refute universal emptiness of this same
short local test at arbitrary nu. Additional scouts at nu=4 also left
length-one and length-four local products nonempty; these scouts are
not promoted to a uniform higher-valuation classification.

An earlier scratch calculation wrote r=24 at phase i+5. Recomputing the
reference through the independent recurrence exposed the error: the
correct value is r=22, pending digit k=23. The producer, complete symbolic
graphs, and failed-extension witness were corrected and recomputed;
the extinction counts (8) remained unchanged. A mutation test explicitly
rejects the old value. Matching only layer counts would have missed this
mistake, which is why the checker compares reference formulas and full
affine states as well.

## 7. Reproduction and preservation

```sh
python3 -B scripts/certify_odd_single_critical_depth.py
python3 -B scripts/validate_odd_single_critical_depth.py
python3 -B -m unittest tests.test_odd_single_critical_depth -v
```

The deterministic compressed certificate binds the proof, implementations,
tests, frozen prerequisite certificates, and realization checkpoint
`results/realization_checkpoint_verification.json`, SHA-256
`2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa`.
All 3480 non-overview bindings are preserved. This package uses only new
files and does not alter the earlier late-critical or interval packages.
Tests cover independent positive verification, missing cases and states,
changed carry bits, false finite parameter cutoffs, incorrect reference
values, premature extinction, false temporal scope, whole-root mutations,
exact integer bounds, remote witnesses, interval merging, and parity guards.
