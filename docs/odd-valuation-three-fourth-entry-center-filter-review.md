# Independent review of the fourth-entry center filter

**English** · [简体中文](odd-valuation-three-fourth-entry-center-filter-review.zh-CN.md) · [Topic index](topics.md)

## 1. Result, assumptions, and independent checks

The [center-filter package](odd-valuation-three-fourth-entry-center-filter.md)
passes an independent arithmetic and mathematical review. Its exact
three-row terminal gate describes the width-(2L-1) entering language
provided the three stated exclusions hold:

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^4(P1)=empty.

The arithmetic of the last two centers actually holds for every odd
m>=3, with b=2m+1. The temporal conclusion still needs the stated
stationary, single-critical, valuation-three hypotheses and exclusions.
In particular, this review does not apply the fourth-predecessor
exclusion to base224691: that base has a genuine complete fourth
predecessor and lies below the frozen uniform threshold.

The new [checker](../scripts/review_odd_valuation_three_fourth_entry_center_filter.py)
does not import or run the author verifier. It parameterizes the residual
sum T directly, proves all digit inequalities by exact rational
Fourier-Motzkin elimination, and separately compares integer center
arithmetic with the filter. The [report](../results/odd_valuation_three_fourth_entry_center_filter_review.json)
binds the reviewed source hashes. No claim is made that every locally
accepted terminal tuple is reachable from the exterior roots.

## 2. Independent reconstruction of the terminal rows

Raw states are (a,d,e,f,p). For the row nearest P1, the frozen exact
interval lift supplies terminal rho=p+e-f=1. The length-one interval
has odd first-carry parity, so a+d=1. Hence this row ends at

    (a,1-a,e,f,1-e+f).

The preceding actual source has width2L and an empty center. Its two
carry pairs must agree separately, leaving terminal state (g,g,h,h,z).
Its output has middle digit z. These equalities follow from meeting
the two ends of each addition, rather than from a bound on z alone.

For P1->S, the last radial symbol equals the stationary last symbol m.
The one-step encoding x_i=s_i+m(f_i+d_i-1), with d_(L-1)=0, therefore
forces f_(L-1)=1. Alignment E=f makes the terminal low second carry
one. Reference first carries end at00, while rho=1, giving

    (0,0,1,F,F).

The final high bit is free in the necessary prefix relation and is
selected by the actual center calculation below. Its freedom must not
be confused with permission to choose z independently of row two.

## 3. Necessity, sufficiency, and a different unbounded parameterization

Let u be the first middle digit in the map into P1. Then

    u=2z+a-b(1-a),
    v=2u+e-bf, p=1-e+f,
    T=v+p=2u+1-2mf.

The parity of u is odd. Its legal range is therefore1..2m-1. The
following first addition has both digits T and carry zero at either
end, so T must be in0..2m. The case f=0 requires u<m; the case f=1
requires u>=m. At the one exceptional value u=m, the digit v=e-1
forces e=1. Conversely these restrictions give legal u,v,p,T and close
both additions. This proves the exact filter without a finite census.

To check sufficiency independently of the author's u wedges, write

    m=2h+1, h>=1; T=4k+c, c in {1,3}.

All possibilities, with integer h,k, are as follows:

| c | f | u | v | p | k range |
| ---: | ---: | --- | --- | --- | --- |
| 1 | 1 | 2h+2k+1 | 4k+e-1 | 2-e | 0<=k<=h; k>=1 if e=0 |
| 3 | 0 | 2k+1 | 4k+2+e | 1-e | 0<=k<=h-1 |

For a=1, z=(u-1)/2; for a=0, z=(u+b)/2. These give respectively
(h+k,3h+k+2) in the first row and (k,2h+k+2) in the second.
Every expression is integral. The final carry is $F=0$ when $`T<m`$ and
$F=1$ when $T\ge m$. For each of the 16 choices of $c,a,e,F$, the checker
forms its exact linear domain in h,k. To prove a digit inequality
D>=0, it appends D<=-1 and eliminates both rational variables. The
result is inconsistent in all 224 digit-bound checks. Rational
infeasibility proves integer infeasibility, so no lattice points or
unbounded parameter tails are omitted.

This parameterization also proves exhaustiveness: every legal odd T
in1..2m-1 belongs to exactly one row of the table. For T=1 only e=1
is permitted; every other T allows either e. Either a is locally
permitted. Thus there are4m-2 choices (a,e,f,z), m residual sums,
and16m-8 tuples after the two independent empty-center bits g,h.

The residual integer is

    q_T=2T(b+1)+1.

Its retained digits are [2T+1,2T,0] for T<m, and
[2(T-m),2(T-m),1] otherwise. The leading zero in the first branch is
part of the retained-width state. Directly adding [T,0] to its reverse,
then adding that first sum to its reverse plus one, proves the
width-two predecessor claim. When T=1 modulo four, the width-one
digit (T-1)/4 similarly maps to retained digits [T,0]. Neither
construction says anything about subsequent S entry.

## 4. Reflection and exact language reconstruction

For the outer last row, a reflected target has bits (d,a,f,e).
Substitution in the raw equations gives equal first digits

    u0=x+a-bd

and equal second digits v0=2u0+e-bf, with the new pending digit also
v0. If x is even, replacing the synthetic final pair sum by middle
digit x/2 produces exactly this actual odd-width middle column. Raw
digit bounds imply0<=x/2<b. Conversely an actual middle column has
these reflected bits and even synthetic input. Thus reflection is an
equivalence, not merely a necessary parity test.

A complete three-row path starts at the genuine exterior Q roots.
Reflection closes its outer row; equality of each carry pair closes
the empty center of its second row; the filter closes its inner row
and the final P1->S map. Pair sums determine both additions, so
arbitrary legal splitting of the recovered outer source sums causes
no compatibility problem between consecutive actual words. The final
P1->S high carry is chosen to match F from the center calculation.
This reconstructs four defined maps and proves sufficiency.

Necessity is obtained by reading those same four maps from outside
in. The frozen horizon exclusions make four the only possible first
entry time from width2L-1. Hence the reconstructed language is exactly
the entering language under the premises, and every accepted source
first enters at time four. The claim is not that the language is
nonempty in every base, nor that its local terminal count equals its
complete-root count.

## 5. Controls, failed shortcuts, and preservation

The independent literal calculation uses integer quotient/remainder
and width-two reversal, rather than the author's digit-list adder.
It exhausts every a,e,f,z for m=3,7,9,17,33,1753, totaling 29200
choices. Separate reflection checks cover all416 bit/digit cases in
bases7 and19. The three last columns of the frozen base3507 short
witness are checked through the frozen sum/difference raw engine.
Saved digits independently identify their inputs, outputs, pending
digits, source middle digit206, and final residual [3468,3468,1].
Full-prefix reachability and complete literal-map validity are imported
from the frozen validated witness, without replaying its product.

Changing the exceptional u=m bit condition would admit an illegal
digit -1; the controls reject that change. Changing the first target
carry in each saved raw column is also rejected. A parity-only
exclusion fails because unequal terminal first carries are compatible
with a one-digit center. A local-center emptiness argument fails
because the table realizes every permitted T. Any subsequent exclusion
must use complete prefix history, reflection, or future residual
dynamics.

The baseline is results/valuation_three_uniform_checkpoint_verification.json,
SHA25629bc02b32fb08737780957487cf01cedafb3370e99684b4d5f6d4827f5cf2aee.
All2300 direct bindings are checked before and after this review. Only
this new note, checker, and report are produced. No historical producer,
old test suite, or large old product is rerun. This is an independent
exact arithmetic review and written proof, not proof-assistant
formalization.

```sh
python3 -B scripts/review_odd_valuation_three_fourth_entry_center_filter.py
```
