# Results and proof guide

**English** · [简体中文](results.zh-CN.md)

[Project](../README.md) · [Documentation](README.md) · [Verification](verified/README.md)

Start with the [index by base](bases.md) for the examples found by
Tab Ye in LychrelF and their relationship to earlier work. This guide
connects the main statements to proofs, certificates and replay commands.
For worked examples of the counting, growth and matrix rank results,
see [Beyond individual Lychrel numbers](related-research.md).

## New results

| Question | Result | Evidence |
|---|---|---|
| Can all predecessors have no predecessors of their own? | Yes. For $b=2^m$ with $m\ge2$, there is a target at **every width from 23 onward**. Both target and ancestors are strict Lychrel numbers. | [Exact count](power-roots.md) · [Lean](../formal/RootCount.lean) · [Nine-base growth bounds](root-images.md) |
| Which bases have new seeds? | [One-run searches](return-minima.md) add 62 bases, including 33 odd bases. The full catalogue now has [846 bases](bases.md), including 147 odd bases. | The additional batches cover [seven bases](../results/return_lean.json), [54 bases](../results/single_lean.json) and [base 146866329](../results/nine_lean.json). |
| How does the catalogue reach 846? | The archived 209, the 62 one-run additions and 13 four-step constructions are joined by [126 more bases](bases.md#base-five-and-other-paired-returns), [eight six- or eight-step constructions](short-cycles.md), [121 from the four-step survey](four-survey.md), [122 from its extension](four-extension.md), [172 through a million bases](four-million.md), [three from repeated exterior schedules](center-powers.md), [two odd bases with disjoint pairs](eight-examples.md), [base 5954](deep-centers.md), [base 17666](center-branches.md) and [six more eight-step bases](broad-centers.md). | [127 packed proofs](packed-digits.md) include six earlier bases. [138 paired proofs](../results/paired_lean.json) include 13 previously listed bases. [Base five](quinary.md) contributes one more. The [1,583,958-digit proof](#a-long-proof-in-base-4073906) completes the four-step group. |
| Which bases admit six-step returns? | [Exactly 16 through 100,001](six-returns.md), allowing any number of growing blocks. Only 197 can grow a single nonconstant word in six steps in this range. | [17 Lean witnesses](../formal/SixExamples.lean), [finite census](../results/six_returns.json), [all-base interior test](triple-spectrum.md) and [nonconstant examples](triple-197.md). |
| What happens in base seven? | Through 42 steps, [3,161 digits at each end](seven-matches.md) can match at multiples of 2 or 3 only. Each such period permits [arbitrarily many finite repetitions](end-recurrence.md). | [No growing words through 42](seven-returns.md) · [Lean examples](../formal/ReturnFrames.lean) · [41-step witness](../formal/SevenRecord.lean) |
| Can we count orbits rather than starts? | In base five at least 100,017,707,001,094 disjoint trajectories start at 3,000 digits. In base nine at least 394,408,042,824 start at 1,000 digits. | [Base five](quinary-orbits.md) separates a formal lower bound from a stronger graph count. [Base nine](nine-word.md) gives a generating function. |
| Can a starting palindrome avoid every later palindrome? | Yes in [base five](quinary-palindromes.md), at every length from 1,729 onward. | [Four Lean examples](../formal/QuinaryPalindromes.lean) and a [verified growth inequality](../results/quinary_palindrome_graph.json) for the count. |
| Can we decide whether two trajectories meet? | In [coded families](return-codes.md) in bases 426, 802, 2313 and 134216195 they meet exactly when the messages agree and the middle lengths are congruent modulo the growth. | [Arbitrary messages and counts](../results/return_proofs.json) were replayed with both kernels. |
| Can finite automata recognize Lychrel numbers? | In bases 3, 5, 6, 9, 11, 13 and all powers of two, both languages and their difference are [nonregular](lychrel-intersection.md). | [Lean and Nanoda](../results/intersection_lean.json) and the [base-five proof](../results/quinary_sets_lean.json) check unbounded encodings in which set intersection controls palindrome avoidance. |
| Can the decimal bounds be tightened? | The thirteenth positive-time visit requires at least 106 additions. The long-run upper density is at most $23/254$. | Independent C++ readers check the [short window](decimal-window.md) and [frequency bound](decimal-frequency.md). Lean also checks the counting argument for the latter. |
| How far has 196 been checked? | The first **200,000,000 additions** avoid palindromes and reach 82,782,773 digits. A separate 104-sum certificate at step 120,461,000 covers the next 599 steps. | [Full replay](decimal-checkpoint.md), [104 sums](decimal-chain.md), [backward pruning](decimal-refine.md) and the [exact finite test and infinite criterion](decimal-horizon.md). |
| How long can the ends protect every middle? | For every $d\ge73$, [a choice of decimal sums](decimal-wave.md) protects $\lfloor57d/8\rfloor-48$ additions. At 400 digits eight words reach 1,371 and one reaches 1,378. | [Construction and examples](../results/decimal_wave.json) · [Lean verification](../results/decimal_wave_lean.json) |
| Can a 53-step return continue forever? | Matching all 55,143 prescribed outer sums at every step from the original phase lasts at most **130 additions**. Infinite repetition of the growth bits alone remains open. | Lean checks the [phase bounds](decimal-seam53.md) and the [bounded-start criterion](decimal-extension.md). The [945-step exclusion](decimal-exclusion.md) uses a separate finite computation. |
| Which decimal matches can be extended to any depth? | Through 47 steps the exact threshold is [21,145 pairs](decimal-depth.md). Only multiples of 8, 11 or 12 reach it. | [Lean proof of 21,144 after 34 steps](../formal/DecimalRecord.lean) and [the finite search](../results/decimal_depth.json). |
| Can a palindrome intervene before a decimal match? | Through 47 steps, [28 pairs rule this out](decimal-palindrome.md). With 27 pairs the possible widths are [63 and all integers from 65](decimal-spacing.md). | [All-width existence theorem](../formal/DecimalTable.lean) and [marked search](../results/decimal_palindrome.json). |
| What if several blocks can grow? | In base five the minimum return period is 22. In decimal no period through 33 works. | [Word returns](word-exterior.md) and the [435-pair threshold](decimal-ends.md) use finite graph calculations. |
| What about a decimal string of nines? | For four or more nines any later palindrome takes at least twice the starting length plus 10,000 additions. | [The proof](maximal-repdigits.md) combines a formal bound with [two finite checks](../results/nines.json). |

### Decimal waiting times and common trajectories

A root is a positive integer without a positive predecessor. The distinction matters for 196. If an input reaches a later term of 196, all subsequent tests agree after adjusting the time index. Any earlier times must still be checked separately.

| Question | Result | Evidence |
|---|---|---|
| How long does a random integer wait? | For a uniform $D$-digit input, the probability of a palindrome by $4\log_{10}D$ steps tends to zero. At a million digits the probability through step 12 is at most $2^{-15}$. | [Finite bound and probability proof](decimal-samples.md) · [Integer certificate](../results/decimal_samples.json) · [Lean scope](../formal/Sample.lean) |
| How long can seven outer sums force a wait? | Among 846,825,858 words, 107 have minimum 46 and ten have minimum 47. None has a larger minimum. Each of the ten permits a first hit on step 47 at every width from 61 onward. | [Classification](decimal-seven-pairs.md) · [Fixed widths](decimal-separated.md) |
| How much padding protects every middle? | Placing an arbitrary middle between two copies of `196`, **24 zeros on each side of the middle** are necessary and sufficient to protect steps 1 through 139. | [Exact thresholds](decimal-padded.md) · [Witnesses](../results/decimal_padded_lower.json) |
| Can many integers reproduce two copies of 196? | A Pell recurrence counts all third preimages of $7436(10^{n+4}+1)$. At every $L\ge41$, at least $10^{\lfloor121L/200\rfloor-8}$ starts of width $L$ reproduce the palindrome times of the corresponding double copy forever. | [Three steps](decimal-pell.md) · [Nine steps](decimal-nine.md) |
| How many starts work with room for an arbitrary middle? | For $r\ge0$, at least $10^{20499994+r}$ starts of width $33333340+r$ avoid palindromes from time zero through 100,733,743. | [Three-step bound](decimal-pell-lift.md) · [Nine-step improvement](decimal-nine-open.md) |
| How many roots avoid palindromes for 200 million steps? | At 25,662,450 digits, at least $2.6\times10^{15794460}$ roots do so, including time zero. At most a fraction $10^{-3382904}$ of all such survivors at this width have a positive predecessor. | [Transfer at 62 million](decimal-bridge.md) · [Next 100 million steps](decimal-checkpoint.md) · [Root estimate](decimal-moment.md) |
| Can a middle block force a root? | Three digits are necessary and sufficient. Exactly 512 triples work for arbitrary equal-length flanks. The term at step 100,000,001 from 196 has about $3.850446\times10^{13361470}$ nonpalindromic roots as immediate predecessors. | [Middle obstruction](decimal-obstruction.md) · [Counting roots at a checkpoint](decimal-middle-roots.md) |
| When are almost all predecessors roots? | Of at most $2^k$ parents of one integer, at most $F_{k+2}$ have a parent. At widths $2n+2$ and $2n+3$, the exact uniform size threshold for families selected by their next term is growth faster than $2^n n^k$ for every fixed $k$. | [Fibonacci bound](decimal-proportion.md) · [Cubic estimate](decimal-moment.md) · [Sharp threshold](decimal-threshold.md) |

The [commands](commands.md) separate saved checks, new searches and proof
replay. The original research package below retains its published counts and bounds.

## Verified research supplement

The [release guide](verified/README.md) links the Lean sources,
C++20 searches, independent Python checks, proof exports and logs.
It includes a [table of all attaining inputs](verified/appendix-middle/README.md)
for the first twelve decimal palindrome-visit records. The underlying
research checkpoint is [da9da84](https://github.com/TabNahida/LychrelF/commit/da9da84de4bebf6241cdb3a88b85be5a00175b89).
The linked appendices include subsequent extensions.

* In decimal, continue reverse-and-add after a palindrome. The earliest
  twelfth positive-time visit is at step 53. If time zero counts, it is at
  step 52. The [complete criterion](verified/appendix-exact/README.md)
  characterizes every equality case.
* For every positive decimal input, the first `t` additions produce at
  most $\lfloor(t+59)/7\rfloor$ palindromic outputs. See the [sharp additive constants](verified/appendix-seventh/README.md)
  and [the restrictions on 196](verified/appendix-orbit/README.md).
  Whether 196 ever reaches a palindrome remains open.
* The [single-step test](verified/appendix-hit/README.md) treats
  every base and both conventions. The [period exclusions](verified/appendix-frontier/README.md)
  apply only to the specified single-run model. In base four the
  [extended finite check](verified/appendix-290/README.md) for 290
  covers 4,194,304 additions without deciding the strict minimum.

To restore and check the complete research package from this checkout
with Python 3.11 or later, run `python3 -I -B docs/verified/restore.py`.
This compares the saved material and its hashes. Instructions for
rerunning the independent proof kernels appear in the [release guide](verified/README.md).

## Ordinary Lychrel numbers

The decimal question for **196 remains open**. Here are direct positive
results in other bases. Every strict example also satisfies
the positive-time convention.

* The [least positive-time examples](positive-steps.md) in bases
  two and four are 22 and 255 respectively, written in decimal.
  In base four $`255=[3,3,3,3]_4`$ is itself palindromic.
  The strict minimum there is **290 or 318**. The [extended check](verified/appendix-290/README.md)
  found no palindrome through 4,194,304 additions, a finite bound.
  For $b=2^m$, $m\ge1$, the maximal repdigit $b^\ell-1$,
  $\ell\ge1$, avoids positive-time palindromes exactly when
  $m\ge2$ and $\ell\ge4$. See the [Lean classification](../formal/Repdigits.lean).

* In **base three**, the 63-trit integer `381698223879930462812214215217`
  (written here in decimal) reaches $W(5)$ after 55 additions. The
  [elementary proof](ternary-lychrel.md) verifies
  $T_3^{20}W(k)=W(k+6)$ and a fixed mismatch at every phase.
  The [reverse search](ordinary-ancestry.md) proves minimality
  among ancestors of this particular word, leaving global minimality open.
* In **bases three and six**, finite words over three symbols describe
  infinitely many mutually disjoint forward trajectories. The
  [base-six constructions](base6-orbits.md) each return in
  twelve steps. The [Lean proof](../formal/CodedLychrel.lean) treats
  ordinary integers, including the short ternary seed and separation
  of the two base-six families. At exact widths $86+2n$ and $112+2n$
  respectively, [certified list sizes](formal-suite.md) give at least
  $1.136405^n/15$ and $1.618033^n$ disjoint trajectories.
  See [prior work and scope](release-evidence.md).
* For **every $b=2^m$, $m\ge1$**, the [five-digit seed](power-entrance.md)
  $s=b^4+b^3-2$ avoids palindromes forever. Its width at time $2+t$
  is exactly $7+\lfloor t/(m+1)\rfloor$. Its second iterate has
  $(3b^3-2b^2-3b+5)/3$ positive ancestors including itself. The least
  of these is $s$. The [Lean count](../formal/PowerCount.lean) includes
  a duplicate-free enumeration and a membership equivalence. In fact,
  [the seven-digit target has no palindromic ancestor](even-entrance.md)
  **if and only if** the base is a power of two. In decimal, the
  target 1,098,900 has exactly 921 positive ancestors including itself.
  All reach a palindrome within 13 additions.
* The [finite catalogue](../results/ordinary_catalog.json) checks 231
  witnesses and selects one in each of **209 bases, 72 odd**. It combines
  200 one-run examples, six additional bases from the paired search
  (3, 6, 8, 9, 11, 16) and earlier examples in bases 2, 17 and 26.
  It also rechecks the earlier examples in 4 and 11. The
  [formal catalogue](catalogue-lean.md) proves avoidance for
  every selected seed with both Lean and Nanoda replay.
* [Thirteen further bases](bases.md#four-step-constructions) have
  explicit words $A_k$ with $T_b^4(A_k)=A_{k+1}$ for all $k\ge1$.
  Their proofs check the outside digits in every phase. The
  [longest displayed seed](base4073906-shell-family.md) in this group
  has 1,583,958 digits in base 4073906.

### A long proof in base 4073906

The [digit file](../results/base4073906_seed_digits.txt.gz) contains
791,970 digits at each end and 18 in the middle. Checking a reversal
digit by digit in a single reduction is expensive. Instead
[BlockReverse](../formal/BlockReverse.lean) checks both directions of
each smaller block. If two blocks are joined, their reversals join in
the opposite order, preserving zeros at their declared widths. Reusing
the two distinct pairs of ends suffices for all four phases.

The [replay report](../results/block_seed.json) records the generated
module hashes and the two kernel checks of 5,146 declarations.
[Regenerate the proof](../scripts/block_seed.py) with
`python3 -B -I scripts/block_seed.py`. This is a large replay.
The final theorem `BlockSeed.avoid` covers every nonnegative number
of extra pairs in the family, including the displayed seed.

## The full inverse orbit of a seven-digit target

For $`A_b=[1,0,b-1,b-2,b-1,0,0]_b`$, continue iteration through
palindromes and include $A_b$ itself. [`FiveRoots.complete`](../formal/FiveRoots.lean)
classifies every positive integer that reaches it, in every base
$b\ge2$. The description uses digit sums and integer equations.

* [Three- and four-digit inputs](mersenne-ancestors.md)
  occur exactly for $b=2^k-1$, $k\ge2$. No shorter input occurs.
* [Five-digit classes](five-chains.md) are disjoint chains.
  For $`[u,v,w,p,q]_b`$ the coordinate $(2b^2-1)(u+q)+b(v+p)+w$
  doubles on every five-to-five step on such a path. The
  [six-digit table](six-ancestors.md) gives every larger
  strict predecessor. [Exact counts](ancestor-counts.md)
  include closed forms on both sides of powers of two. An
  [independent audit](../results/inverse_interval.json) compares
  23,066,610 classes in every base through 1,048,576.
* The [first positive palindrome](entrance-times.md) on these
  paths, when present, occurs by step $\lceil\log_2 b\rceil+3$.
  Delays grow without bound over bases. In decimal the first
  positive time is exactly ten steps after arrival. The input
  27972 has first times 0 and 13 under the two conventions.
* All members avoid palindromes forever under the strict test
  exactly in power-of-two bases. For the positive-time test
  the necessary and sufficient condition is that $b$ is even
  and $A_b$ itself avoids palindromes forever.

~~~sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
~~~

The second command prints the exact seed as a list of digits, most
significant first. The third checks all returns and entrances, including
those in overlapping bases. The seed hash uses comma-separated decimal
digits with no spaces or final newline.

## Scope of the searches and bounds

* For two equally growing periodic blocks with arbitrary finite ends
  and center, the [period census](paired-periods.md) gives minimum
  periods 20 in base three and 12 in base six. It excludes every such
  decimal period through 23. [Temporal graphs](temporal-center.md)
  exclude strictly alternating overflows in base seven at every period,
  plus specific joint overflow and carry patterns in other bases.
  If both overflows and neutral-strip carries alternate, an
  [all-period congruence](alternating-groups.md) excludes 199
  of the 256 base classes. The only odd class left is 9 modulo 256.
* For all positive trajectories, including ones that reach palindromes
  and continue, [two outer pairs](two-pair-growth.md) give a
  length-growth lower bound $1/(2r+3)$ when $N=2^r$, $r\ge1$ and
  $`8N^3-4N^2<b\le8N^3-3N^2`$. The [Lean source](../formal/EndpointGrowth.lean)
  proves finite-time inequalities. The [dyadic extension](dyadic-growth.md)
  improves the one-pair bound for $2^{D-2}-2D+4$ bases with $D$ binary
  digits, $D\ge5$. [Local cycle means](growth-means.md)
  give independent bounds in ten small bases.
* [Inserted closed walks](paired-orbits.md) count disjoint
  trajectories. [Preimage counts](paired-preimages.md) allow
  trajectories that meet. [Power-of-two preimages](power-of-two-preimages.md)
  lead to exact [cut ranks](atg-carry-cuts.md) and
  [approximation costs](atg-entropy.md) in arithmetic tensor
  geometry, including [ordered digit pairs](atg-digit-entropy.md).
  On the [five-digit ancestor tensor](entrance-tensor.md), the
  natural cut has rank $b(b-1)$ in every even base. The paired cut has
  rank $m$ for $b=2^m$. At relative Frobenius error $1/2$ the minimum
  real ranks are at least $b^2/2$ and exactly 1 respectively.
  For the [six-digit tensor](six-cuts.md), all ten balanced
  cuts have exact formulas. The natural and best paired cuts cost
  $\Theta(b^3)$ and $\Theta(b)$, even at half relative error.
  For literal orbit codes see [exact ranks](orbit-tensor.md) and
  [spectral entropy](orbit-entropy.md). These results concern
  specified membership tables. They give no general lower bound on
  search time.

Use the [native build and verification guide](native-search.md)
to reproduce the computations. The [archival record](submission-status.md)
identifies the two public snapshots.

## One growing constant run

The original [one-run catalogue](ordinary-one-run-families.md) gives
infinite families of ordinary Lychrel integers in **200 distinct
bases**, including **68 odd bases**. For a short, standalone
proof, take the following digits in **base 4501** and insert k copies
of 1500 at the line break.

    35 3934 1457 3456 2966 1476 2942 1535
    1535 2942 1475 2965 3457 1457 3933 35

For every $k\ge0$ the resulting $W(k)$ satisfies $T^8 W(k)=W(k+1)$.
Every phase has a fixed mismatch. See the [16-digit proof](one-overflow-census.md#1-a-standalone-16-digit-example)
or a second [18-digit proof in base 9213](one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof).

```sh
python3 -B scripts/one_run_catalog.py
python3 -B scripts/one_run_catalog.py 4501 --short
python3 -B scripts/lifted_orbit.py 608818487 0101
```

The mechanism has one constant middle run with finite ends at each
phase. The period counts individual additions. The table lists the least bases for the first eight
attainable return lengths. Multiples of a shorter period count.

| Period | Least base | Proof |
| ---: | ---: | --- |
| 3 | 3,921 | [Optimal period and lengths](one-overflow-ends.md) |
| 4 | 2,076 | [All 30 bases through 100,001](period-four.md) |
| 5 | 1,634,662 | [Short-period minima](short-period-minima.md) |
| 6 | 4 | [All returns through base 200](short-period-minima.md) |
| 7 | 5,348,360,272 | [All growth rates and all finite widths](period-seven.md) |
| 8 | 426 | [Least odd base 2313](return-minima.md) |
| 9 | 3,921 | [Least base 15718074 with growth one](return-minima.md) |
| 10 | 13 | [A return gaining three digits](base13-one-run.md) |

In [base 13](base13-one-run.md) four two-parameter families attain
minimum period ten. In [base 197](base197-one-run.md) the $2^m$ codes
made of $m$ pairs chosen from `01` and `10` give pairwise disjoint
trajectories at each fixed $m$. Shorter verified entrances
have 101 and 369 digits respectively. The [multiplicity theorem](one-run-multiplicity.md)
and [two sharper bounds](odd-one-run-counts.md) count distinct
Lychrel integers, allowing trajectories to merge.

With exactly one digit of growth per return, the [least base over
all periods](one-overflow-census.md) is 3921. A [lifted
congruence](one-overflow-congruence.md) and two exact searches
give [148 period-three bases through one billion](lifted-one-overflow.md).
The [complete languages](lifted-languages.md) include 50 further
binary orbit codes across periods three, five and seven. At every
fixed period, the set of bases admitting one digit of growth has
[natural density zero](one-overflow-density.md). Its infinitude
remains open.

A [second carry congruence](one-run-transport.md) works for
arbitrary growth, including asymmetric carry events. The
[active-prime proof](active-prime-density.md) gives density
zero for fixed $`p>2g`$ with $\gcd(g,2^{p-g}-1)=1$. The
[alternating obstruction](one-run-alternating-obstruction.md)
and [arbitrary-width searches](one-run-frontiers.md) require
period at least 48 in both bases. The [extended exclusions](verified/appendix-frontier/README.md)
raise those lower bounds to **56 in base six and 52 in decimal**. The exclusions leave larger periods and different
interiors open. No result here decides the status of 196 or asserts
literature priority.
