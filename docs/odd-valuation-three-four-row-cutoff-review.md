# Independent review of the large-base four-row cutoff

## 1. Verified result and the meaning of the bound

The [four-row cutoff](odd-valuation-three-four-row-cutoff.md) passes
independent complete affine reconstruction and mathematical scope review.
For every stationary-positive odd base b=2m+1 with exactly one critical
site, v2(b+5)=3, and m>=786433, the complete necessary relation satisfies

    Pre^4(P1)=empty.

Its full local product from the reset superset is empty at relative
boundary 19. Combining the frozen exclusions for P2 and P3 gives
conditional first entry into S within four maps from retained widths
at least 2L, where L is the stationary word's pair length. Loss followed
by recovery is impossible. Five is the number of edges in the excluded
nonstationary-penultimate chain; it is not the first-entry bound.

The review also reduces possible first entry from width 2L-1 to exactly
one horizon: time four, through penultimate word P1. It does not prove
that this horizon is realizable or impossible in each large base. An
exact minimum initial width and an all-width positive growth coefficient
remain additional finite-center questions.

The [verifier](../scripts/validate_odd_valuation_three_four_row_cutoff.py)
imports the frozen independent sum/difference column engine, not the
new producer or its direct-input engine. It reconstructs every saved
affine state and parameter interval. The report is
[here](../results/odd_valuation_three_four_row_cutoff_validation.json).
All objects concern the retained-width auxiliary map Q; the result does
not prove arbitrary Q termination or a new ordinary Lychrel construction.

## 2. Reference range, reset, and root-return review

At the first critical site, the frozen
[noncritical reset argument](odd-valuation-three-local-windows.md)
puts every complete four-row prefix in a set of 32 raw stacks at
relative boundary -3. Every row has first carries 00 and normalized
pending value (m-9)/8. The first three rows have second low carry e=1;
the last row's e and all four high bits f are free. Thus the initial
pending digit is (m-9)/8-e+f. Reconstructing all 32 choices includes
every complete-root path even if some choices are not root-reachable.

The new checker obtains its reference by iterating the stationary
recurrence on pending digits k, independently of the producer's closed
formula:

    k_next=b*(1+d)-2k-1+c-2D,
    r_next=k_next+D-d.

The first-carry classes at boundaries -3,-2,-1,0,1 are A,B,C,A,A.
At boundaries 2 through 19 they alternate B,C. All 23 pending values
are checked against their ordinary stationary class ranges. Every
one of the 22 stationary self-output columns is additionally checked
against the full raw equations for each of the 32 parameter residues.
Raw legality alone would not select the correct ordinary reference
branch, so both checks are required.

Explicitly, for 2<=j<=19,

    r_j=2m+2-3*2^(j-2) at even j,
    r_j=3*2^(j-2)-2    at odd j.

The largest even magnitude is 196608 and the largest odd magnitude is
393216. The B range m+1<=r<=2m-1 and C range 1<=r<=m-1 therefore
hold already when m>=393215. This includes the certified m>=786433
domain. The earlier A values are (m-9)/8, m, and 0; none is root
A(k=1) on this domain. There is consequently no root return in the
window. For a single critical site there is no second interval to
modify any of its columns.

Critical D is covered by exact carry complementation. Replace every
carry bit by its complement, each digit p by 2m-p, and every radial
symbol x or y by 4m-x or 4m-y. The first-sum and second-sum digits
also become their complements, so every raw equation and digit bound
is preserved. Normalized rho becomes 2m-rho. The root A(k=1) would
become D(k=2m-1), which is absent from the oriented A,B,C window.
Thus the same before-root argument works in that orientation.

## 3. Complete independent affine reconstruction

Write m=256u+r, with r in {1,9,...,249} and u>=3072. This disjoint
union is exactly m>=786433 with m=1 modulo eight. There is no upper
bound on u. For every target-bit choice (A,D,E,F), the independent
engine solves

    u_digit+v_digit=y-p-e+bE,
    u_digit-v_digit=a-D+b*(d-A),
    x=u_digit-a+bA,
    p_next=u_digit+v_digit+F-bf.

It checks integral digits, 0<=x<=2b-2, and the five digit bounds on
p,u_digit,v_digit,y-p,p_next. Integer affine inequalities are intersected
using exact rational endpoints. An odd coefficient of u at division by
two raises an error; no parameter parity is silently discarded. Every
case passes this guard. Equal target stacks have their parameter domains
united using exact interval unions.

The reconstruction starts from all reset stacks, computes every target
stack one column at a time, and compares the entire canonical layer
with the certificate. The same count profile occurs in all 32 residues:

| Relative boundary | Raw state/domain records |
| ---: | ---: |
| -3 | 32 |
| -2 | 256 |
| -1 | 800 |
| 0 | 192 |
| 1 | 448 |
| 2 | 288 |
| 3 | 288 |
| 4 | 512 |
| 5 | 928 |
| 6 | 1568 |
| 7 | 352 |
| 8 | 224 |
| 9 | 288 |
| 10 | 320 |
| 11 | 64 |
| 12 | 64 |
| 13 | 128 |
| 14 | 256 |
| 15 | 64 |
| 16 | 64 |
| 17 | 128 |
| 18 | 192 |
| 19 | 0 |

In total the checker compares 736 complete layers and 238592 raw
state/domain records over 704 spatial product columns. It separately
checks 704 stationary raw columns. These counts summarize full symbolic
comparisons, not independent samples at those many parameter values.

Mutation controls reject a missing residue, an omitted reachable stack,
a corrupted pending digit, a changed reference branch, a finite upper
parameter cap, an unsupported all-width conclusion, and the incorrect
first-entry horizon five. No old full product, historical producer, or
old test suite is rerun.

## 4. A simple terminal gap explains the empty layer

The complete four-row frontier at relative boundary 18 contains 192
raw stacks, or twelve normalized stacks, in every residue. Although
the outer rows differ, every stack has the same first two normalized
rows:

    row one: (0,0,1,2m-196606),
    row two: (0,1,1,(3m-393179)/2).

These identities are checked for every raw stack and every parameter
interval in the reconstructed frontier. Both rows have e=1. For row
two, p=rho-e+f therefore gives

    p_2 >= (3m-393181)/2.

The required P1 output at column 18 is

    y_18=r_18+r_19=2m+196608.

Substituting the first row into the full raw equations gives exactly
two possible inputs, over its two possible high bits:

    x_1=196607 or m+196607.

The normalized column identity first gives
rho_next=393214+(2m+2)*(E-f). Its legal range [-1,2m+1] forces E=f
on the stated domain. Thus its low digit is y_18-p_1=393215-f, and
the first-digit sum is 393214+2mf. Digit legality and parity give A=D=0 and
x_1=196607+mf. No other input survives the complete raw enumeration.
The emitted input is the output required by row two. Hence

    p_2-x_1 >= (3m-393181)/2-(m+196607)
             = (m-786395)/2 >= 19.

A legal row's output is p+low with low>=0. Here the offered output
is strictly smaller than its pending digit, so row two cannot take
a column. All 192 four-row stacks die, independently of any future
center or terminal carry choices.

This does not prove a two-row cutoff from its own reset. The third
and fourth rows constrained the earlier complete frontier and forced
the displayed second-row value. Deleting them before that reduction
would introduce additional second-row possibilities. It is the same
reason that base 3507 can have complete double and triple survivors
while its fourth product disappears.

The final inequality alone is positive at some smaller m, but the
complete frontier identities here are certified only on u>=3072.
They do not establish a sharper threshold without checking the omitted
parameter domains. No optimality claim is made for m=786433.

## 5. Temporal implication and the short boundary

The frozen interval theorem says that the penultimate word of any
complete two-edge chain into S is S,P1,P2, or P3. In a five-edge
chain that word has four incoming edges. The new Pre^4(P1) exclusion,
the frozen Pre^2(P2) exclusion, and the frozen Pre^3(P3) exclusion
remove all three nonstationary choices. Discarding earlier edges when
using the latter two exclusions is legitimate because their necessary
relations impose no avoidance condition. Thus the penultimate word is S.

An actual trajectory from width at least 2L supplies all those necessary
edges. First entry at time five or later would contradict this conclusion
on its last five edges. For loss followed by first recovery, pad a
short necessary chain by stationary S self-edges at its beginning; a
longer chain already has five final edges. Both cases contradict the
nonstationary penultimate word. Padding concerns the necessary prefix
relation; it does not claim actual finite-center realizability of the
prepended maps.

Now let the initial width be M=2L-1. Its first image has width 2L,
so the four-map conditional bound leaves only initial horizons one
through five. Reflection of the source middle digit supplies a complete
necessary edge into that first image. The horizons have distinct reasons
for exclusion or survival:

| First-entry horizon | Consequence |
| ---: | :--- |
| 1 or 2 | Excluded by the universal short-boundary lemma. |
| 3 | P2 has no double predecessor; P1 and P3 have odd terminal first-carry parity, incompatible with the empty center of their width-2L source. |
| 4 | P2 and P3 are excluded by their predecessor depths; only P1 remains. Its source has width 2L+1 and one middle digit, so empty-center parity no longer applies. |
| 5 | The reflected full five-edge chain forces S already at time four. |

Thus any width-M source that enters must first enter at time four
through P1. This statement permits the entering language to be empty.
An actual one-digit center can support unequal first carries: for
example in every b=2m+1 with m>=4, choose (a,d,e,f,p)=(1,0,0,0,1)
and center digit zero. Its first digit is one and its second digit is
two, both legal. This elementary center example is not asserted to
extend to a complete P1 predecessor path; it shows the parity argument's
precise limit.

Let T_(2L+3) be the complete actual width-(2L+3) language with prefix S.
The exact entering language at width M is therefore

    E_M=Pre_actual^4(T_(2L+3)).

For each smaller n set E_n=Pre_actual(E_(n+1)), using its exact source
width. If E_M is empty, no smaller source can enter and the exact
minimum is 2L. Otherwise one must determine where these complete
languages first become empty. The base-3507 fifth pullback supplies
that information only in base 3507; it is not a general premise here.

If a minimum B is independently certified, the frozen
[boundary criterion](odd-higher-valuation-short-entry-review.md) gives

    D_star=4+max(0,2L-1-B),
    c=2L-D_star,
    S-depth>=d>=1 implies n>=B+c*(d-1), provided c>0.

No value of B is proved by this package, so no new all-width slope or
positive-growth-cycle exclusion is inferred solely from the cutoff.

## 6. Evidence and preservation

Run only the new independent verifier:

```sh
python3 -B scripts/validate_odd_valuation_three_four_row_cutoff.py
```

The preserved baseline is
`results/valuation_three_selective_checkpoint_verification.json`, SHA256
`cfaaf0cdcba8379a0cb61c042daca461ca140caa9c01930fa8e00b751b83a94f`.
All 2281 direct bindings across 2273 distinct non-overview paths are
checked before and after the reconstruction. The report binds this
note, its checker, the new producer certificate, and the mathematical
dependencies by SHA256. This is a separate author's complete arithmetic
reconstruction and mathematical review, not proof-assistant formalization.
