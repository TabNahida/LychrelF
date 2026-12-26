# Short returns with two growing blocks

**English** · [简体中文](paired-short.zh-CN.md) · [Topic index](topics.md)

## 1. Which bases work?

**★ Tab Ye · LychrelF.** Among bases 2 through 100,001, exactly **160** admit a
four-step return in the model below. The first three are **2, 26, 50**.
The least odd base is **235**. For seven steps the **only** base in this
range is **295**. In particular 295 is the minimum over all integer bases.
Two returning families there never meet, even after different numbers of
additions. For five steps the exclusion extends through **base 2,000,000**.

| Additions | Binary | Equal digits in the long strips, bases 3 and up | Complementary extremes, bases 3 and up | Total bases |
|---:|---:|---:|---:|---:|
| 4 | 1 | 25 | 134 | 160 |
| 5 | 0 | 0 | 0 | 0 |
| 7 | 0 | 0 | 1 | 1 |

See the [complete lists](../results/paired_short.json), the [four-step density bound](neutral-sieve.md)
and the [credits by base](bases.md). The count concerns the existence of
a return. The binary example and several others were already known.
Every accepting base has a palindrome-free example, starting at time
zero. The exclusions hold even if palindromes are allowed.

## 2. What the count covers

Let $T_b$ add a positive integer to its digit reversal in base $b$.
Take fixed digit words $X,U,C,V,Y$ and integers $r,h\ge1$. We require

```math
W(k)=XU^kCV^kY,\qquad |U|=|V|=r,\qquad T_b^p W(k)=W(k+h).
```

The identity need only hold for all sufficiently large $k$. There is
no bound on the finite ends or the gap. A period need not be primitive.
The theorem does not cover unequal growth rates, more than two growing
regions or arbitrary trajectories.

In binary the last bit toggles at every step since the leading bit is
one. No odd period can work. The [known binary family](reference-proofs.md#1-binary-seed-22-an-explicit-four-phase-induction)
`10 1^k 01 0^k` returns in four steps with one new digit per side.
For bases three and four, and for period four up to base 16, use the
[small-base classification](paired-periods.md). It gives no further cases.

For $b\ge5$ the [endpoint inequalities](universal-exterior-growth.md) give
$2g\le p$ for the total length growth $g=2rh$. At each of these three
periods this forces $g=2$ and $r=h=1$. In particular both strips consist
of constant digits. The [carry stabilization argument](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside)
applies to every intermediate phase.

### Why only two cases remain

Put $n=b-1$ and let $q$ be the sum of an opposite pair deep in the
strips. If $q=n$, both carries propagate unchanged. Each next digit
is either 0 or $n$. If the two outputs agree, they are both zero or
both $n$ and remain so throughout the strip, precluding a return to
$q=n$. Otherwise they remain complementary. Call this the **neutral** case.

If $q\ne n$, the carry is forced, low and high. The next digits are
equal. They cannot later enter a returning neutral cycle. Thus throughout
a non-neutral return both digits are the same, say $d_i$ at phase $i$.
The exceptional flat values 0 and $n$ will be covered by the same
reduction.

Take a common exterior cut in the settled strip. Its low carry is
$e_i=\lfloor 2d_i/b\rfloor$. The high coefficient is $-e_i$ at an ordinary
step and $d_{i+1}-e_i$ at an overflow. Replace everything between the
fixed ends by a single run of $d_i$, with its length increased by one
after each overflow. The coefficients at the cut still fit. In detail,
write $D_m=(b^m-1)/(b-1)$ and let $\delta_i$ be the overflow bit.

```math
d_{i+1}=2d_i-ne_i,\qquad
2d_iD_m+(\delta_i d_{i+1}-e_i)b^m+e_i
=d_{i+1}D_{m+\delta_i}.
```

This produces a [single growing run](one-run-boundary-dynamics.md).
Conversely a one-run return growing by two can be split into two equal
variable runs, absorbing an odd leftover digit into the fixed gap.
The [period-four census](period-four.md) contributes its 25 growth-two
bases. Its five growth-one bases are outside this count. Both five-step
hits through two million in the [short-period census](short-period-minima.md)
have growth one. The [seven-step one-run minimum](period-seven.md)
exceeds five billion. These results include the exclusions for flat digits.

## 3. How the neutral search covers arbitrary widths

Use the [exterior and center equations](paired-periods.md) with two
overflow bits. At four steps [equality in the endpoint bound](one-run-alternating-obstruction.md)
forces `0101` for $b\ge17$. At five steps the schedules up to rotation
are `00011` and `00101`. At seven they are `0000011`, `0000101` and `0001001`.

For each schedule the exterior must reach a cut with a fixed vector of
carry bits $c$. A common radius around the center leaves a gap of width
$2R$ or $2R+1$. At overflows the parity toggles. Use an H shift for an
even input and an L shift for an odd input, leaving ordinary steps O.
At the inner strip boundary the coefficients are

```math
(\alpha_i,\beta_i)=(b^{u_i}c_i-1,\ 1-b^{d_i}(1-c_i)),
\qquad (u_i,d_i)=
\begin{cases}(1,0)&\text{H},\\(0,1)&\text{L},\\(0,0)&\text{O}.\end{cases}
```

From here remove one opposing pair per phase until an empty or
one-digit gap closes the equations. For a fixed base and period
there are finitely many cuts. The two searches report a negative
decision only after exhausting a necessary side of this test.

* At period four rotate to an even initial length. Complementing the
  gap flips all carry bits, so the center needs just the eight words
  ending in zero. At the exterior test the actual word, its two-step
  rotation and both complements. The leading-digit rule prevents
  simply assuming complement symmetry at the exterior root.
* At odd periods the programs first explore the exterior. On large
  components they switch to a two-ended test of each remaining carry
  vector. For every reachable vector they check both center parities.

The [first program](../scripts/paired_short.cpp) propagates intervals
of sums and solves the [center group](../scripts/paired_join.hpp)
backwards from the demand at L. The [audit](../scripts/audit_paired_short.cpp)
uses the individual inverse cuts at period four. It enumerates the
center carry choices directly. At odd periods it uses a separate
exterior enumeration with explicit bits and tries the first low digit
at L, following the remaining columns forwards. Both use the cut
layout in [return_cuts.hpp](../scripts/return_cuts.hpp). Their search
orders and counts can differ.

Only **three** exterior targets remain at five steps through base
2,000,000, two in base 11 and one in base 41. All fail at the center.
At seven steps the five exterior bases are **55, 77, 242, 295, 1399**.
Only base 295 closes, at both parities. A matching exterior on its own
would have included four false positives.

## 4. Two families that can never meet

In base 295 both use overflow schedule `0000101` and carry word
`0011011`. The fixed ends have width 137 each. The two initial
gaps have widths 112 and 123, giving **386 and 397 digits**. After
the first 137 digits insert $k$ copies of 294 and before the last
137 digits insert $k$ zeros. Seven additions change $k$ to $k+1$.
The mismatch depths, starting at zero, are `0, 1, 0, 0, 0, 0, 3`.

A single length parity cannot distinguish two orbits after arbitrarily
many shifts. Instead let $\ell_t$ denote the digit length at time $t$
and sum a full window. Whenever $\ell_{t+p}=\ell_t+g$ at every step,

```math
S_t=\sum_{j=0}^{p-1}\ell_{t+j},\qquad S_{t+1}-S_t=g,\qquad S_t=S_0+tg.
```

Two orbits with a common period can therefore meet only if their
initial sums agree modulo any common divisor of the growths. Here
the sums at $k=0$ are **2704 and 2781**. A change of parameter adds
$14k$ to a sum, and a step adds two. Opposite parity rules out every
meeting. The argument compares the two families. Within either family
consecutive parameter values lie on the very same trajectory.

See the [general Lean lemma](../formal/RunInvariant.lean),
[base-295 application](../formal/PairedSeven.lean) and
[replay record](../results/paired_disjoint.json).

## 5. Reconstructing the integers

The [digit file](../results/paired_digits.txt.xz) has **139 rows in
138 bases** and 3,686,531 digits, written most significant first as
comma-separated integers. Use the [row index](../results/paired_seeds.json)
for the base, width, carries and checksums. Besides the 134 neutral
four-step rows and the two seven-step rows it includes examples in
bases **20, 77 and 2993**, returning after 8, 6 and 10 steps respectively.
The longest row has 158,376 digits in base 99,314.

For each phase split the seed into $XCY$ with $|X|=|Y|=w$ and
$|C|=s$. Write $x,c,y$ for their numerical values. Insert $k$ copies of
$a$ after $X$ and $k$ copies of $n-a$ before $Y$. Choose $a$ as $n$
times the **preceding** carry bit, wrapping around at the first row.
For $z=b^k$ the numerical value $V$ satisfies

```math
nV=ny-(n-a)b^w+(nc+n-a-ab^s)b^w z+(nx+a)b^{s+w}z^2.
```

Check the three coefficients of the sum with its fixed-width reversal
against the next phase. At the wrap replace $z$ by $b^h z$. The stored
mismatch in the first $w$ positions remains for every $k$, so all
phases avoid palindromes. This verification uses only the explicit
words. It is independent of the search graphs.

The first two commands below extract both base-295 rows and check
the full collection. The next group reproduces the C++ census and
its witnesses. The last group needs the [proof tools](verified/README.md).
It regenerates the large Lean modules locally. One seed per base
suffices for the [kernel report](../results/paired_lean.json).
The two base-295 families are checked together in the separate proof.

```sh
python3 -B -I scripts/paired_seeds.py --base 295
python3 -B -I scripts/paired_seeds.py

xmake -j 2 paired_short audit_paired_short
python3 -B -I scripts/paired_short.py
python3 -B -I scripts/paired_seeds.py --search

python3 -B -I scripts/paired_disjoint.py
python3 -B -I scripts/paired_seeds.py --lean --keep build/paired-lean
```
