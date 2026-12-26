# Ordinary Lychrel numbers in bases three and six

**English** · [简体中文](release-evidence.zh-CN.md) · [Topic index](topics.md)

For the full preliminary release see the [base index](bases.md),
[extended verification](verified/README.md) and [archive record](submission-status.md).
This note records the earlier comparison for bases three and six.

Evidence reviewed on 19 December 2026 against revision
`45c0a7e1795537237495476398fbc65dc23498c8`. This is an AI-assisted research
note for human review. It makes no claim of priority or peer review.

Let $`T_b(n)=n+\mathrm{rev}_b(n)`$ on positive integers. Reverse
the canonical base-$`b`$ digits, allowing leading zeros in the reversal.
The results below use the strict test from time zero. They also
imply avoidance at positive times under [VanLandingham's
convention](positive-steps.md). Two
trajectories meet if some iterates agree, possibly at different times.
All integers below are in decimal unless specified otherwise.

## 1. The strongest evidence

**Base three.** The 63-trit integer $s=381698223879930462812214215217$
is Lychrel. The [elementary proof](ternary-lychrel.md) starts with
the 86-trit integer $W(0)=47106480716982528063238617216632341636176$.
Insert $k$ zeros after its first seven trits and $k$ twos before
its last seven to obtain $W(k)$. Then
```math
T_3^{55}(s)=W(5),\qquad T_3^{20}(W(k))=W(k+6)\quad(k\ge0).
```
The first 55 additions avoid palindromes. Each of the 20 phase
identities is quadratic or lower in $3^k$, so three evaluations
suffice. Fixed unequal digit pairs survive every insertion. A
[separate finite reverse search](ordinary-ancestry.md) makes $s$ the
least palindrome-free ancestor **of this particular target $W(5)$**.
A smaller integer could meet the trajectory later.

**Infinitely many disjoint trajectories.** The [ternary construction](ternary-lychrel.md)
and [two base-six constructions](base6-orbits.md) each encode any
finite word over $`\{0,1,2\}`$ by nesting pairs of digit blocks. One
return prepends six zero symbols in 20 additions in base three, or
three in 12 additions in base six. Within a construction, two paths
meet exactly when removing the initial zero symbols leaves the same
word and the two removal counts agree modulo six or three respectively.
The two base-six constructions never meet each other. Words beginning
in 1 or 2 already supply infinitely many distinct trajectories.

**Relation to prior work.** The preprint
[Two Infinite Families of Base-6 Lychrel Numbers](https://doi.org/10.5281/zenodo.24706997)
established six disjoint trajectories in base six. Comparing its
[xForm0 and yForm0](https://github.com/mathdiscoveries/lychrel-base6/blob/main/Challenge.lean)
with the [98-digit centers](../results/base6_orbits.json) gives
$`T_6^4 y(k)=A_{\emptyset}(k)`$ and $`T_6^4 x(k)=B_{\emptyset}(k)`$.
For $k\ge1$ these are the phase-eight words with $k-1$ padding
pairs advanced four steps. The case $k=0$ follows by addition.
Thus empty or all-zero codes meet the six earlier paths. Every code
containing a nonzero letter avoids all six.

## 2. What the checks establish

Run these commands from the repository root with Python and Lean 4.35.0.

~~~sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/verify_base6_orbits.py
python3 -B scripts/verify_coded_orbits.py --lean
~~~

The [Lean source](../formal/CodedLychrel.lean) defines digits by
division and proves the results for natural numbers. Its
[17 audited declarations](../results/coded_orbits_lean.json) cover
explicit seeds, all codes, return identities, unboundedness,
separation of normalized codes and separation between the two
base-six families. The short seed joins the unpadded fourth phase
after 39 additions in Lean. Python instead checks the entrance to
$W(5)$ directly and [verifies 44 rows and 132 block insertions](../results/coded_orbits.json).
The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
The ancestor minimum, identification with the earlier formulas, counting
arguments and exhaustive searches below are separate from this audit.

## 3. Results with finite searches

| Return mechanism | Established range |
| --- | --- |
| [Two equally growing words](paired-periods.md) | For $W(k)=XU^kCV^kY$ with $`0<\lvert U\rvert=\lvert V\rvert`$, require $T_b^p W(k)=W(k+h)$ for all large $k$ and a fixed integer $`h>0`$. Arbitrary finite ends and center are allowed. In base three only period 20 occurs through 29. In base six only 12 occurs through 23. Decimal has none through 23. |
| [One growing constant run](ordinary-one-run-families.md) | Each phase has fixed finite ends and one repeated digit, which may change with the phase. The catalogue exhibits 200 bases, including 68 odd bases. Periods 1 and 2 are impossible. The [least bases at periods 3 to 6](short-period-minima.md) are 3921, 2076, 1634662 and 4. At [period 7](period-seven.md) the minimum is 5348360272. |
| [One-run exclusions](one-run-frontiers.md) | The original lower bound was 48 in both bases. The [extended checks](verified/appendix-frontier/README.md) raise it to 56 in base six and 52 in decimal. |

The [paired computation](../results/paired_periods.json) covers 14,218
schedules. Its [independent audit](../results/paired_periods_audit.json)
checks the graphs and 292 phase identities across 26 certificates.
Replay it with `python3 -B scripts/verify_paired_periods.py` and a C++20
compiler. The two catalogues together cover 206 distinct bases, 71 odd,
with base four their sole overlap. Neither search decides the decimal
orbit of 196.

**Earlier work.** A [1996 account](https://www.mathpages.com/home/dseal.htm)
gave related families in several bases. The [dated records](https://github.com/dew-web/lychrel-self-similar/blob/main/docs/PRIORITY.md)
and [archived software for self-similar reverse-and-add cycles](https://doi.org/10.5281/zenodo.25300068)
include a base-nine family, a decimal exclusion through period 23
for paired extreme-digit runs, and base-six period-12 families.
Here the equal-length blocks may be arbitrary periodic words.
Searches for ternary families and the explicit seeds found no matching
earlier proof in the sources reviewed. This leaves priority open.

## 4. Sequence comparisons

The following are mathematical comparisons for human review.

1. **Bases admitting a period-three return.** List in increasing
   order the integer bases $b\ge2$ for which there exist canonical
   nonpalindromic words $`P_i(k)=X_i d_i^{k+c_i}Y_i`$ for $i=0,1,2$,
   with fixed finite ends, digits $d_i$ and integer offsets $c_i$.
   Require $`T_bP_0(k)=P_1(k)`$, $`T_bP_1(k)=P_2(k)`$ and
   $`T_bP_2(k)=P_0(k+1)`$ for all sufficiently large integers $k$.
   The first 12 bases are
   $3921,9213,20189,34742,134898,140582,142493,222069,284789,330114,381858,516657$.
   The [census](lifted-one-overflow.md) gives [148 witnesses](../results/lifted_one_overflow.json)
   through $10^9$. The 56 entries through 56,181,149 agree with an
   [earlier enumeration](../results/period_three_census.json).
   Infinitude is open.
2. **Orbit counts in either base-six family.** For $n\ge0$, count
   words of weight $n$ on three letters of weights $1,3,4$ respectively,
   excluding the prefix 000. This counts trajectories by the smallest
   number of inserted digit pairs among representatives in that family.
   The counts begin $1,1,1,1,3,5,7,11,19,31,49,79$.
   Removing words starting with 000 gives the generating function
   $(1-x^3)/(1-x-x^3-x^4)$. This proves exact agreement with
   [OEIS A126116](https://oeis.org/A126116), giving an orbit interpretation
   of an existing sequence.
3. **The proven ternary trajectory.** $a(n)=T_3^n(s)$ for $n\ge0$
   begins $381698223879930462812214215217$,
   $435493080308554205344556838490$, $870512667007381264859465684684$,
   $1724122189354568406064938824440$. These are examples for
   [A077404](https://oeis.org/A077404). The proof bounds
   [A060382](https://oeis.org/A060382) at base three by $s$ from above.
   It leaves [the trajectory of 103](https://oeis.org/A077408) and
   [minimality among merging trajectories](https://oeis.org/A077405) open.

The [OEIS public term file](https://oeis.org/stripped.gz) dated
19 December 2026 at 05:34 UTC contained 402,964 entries. Its compressed
SHA-256 digest was
`205b91529c3d7077dafad020fe669c419fde58fc65c0799c2a3e0cf5a3e0ea9f`.
Searching comma-delimited terms found neither the first four bases
nor the four starting with 9213 as consecutive terms. None of the four displayed ternary
trajectory values appeared individually. The count sequence matched
A126116. This screening covers stored terms only, leaving equivalent
definitions and extended tables to check.

## 5. Scope of this local review

This document records evidence and constraints only. It contains
no proposed editorial comments or assertions of acceptance.

* [Zenodo](https://support.zenodo.org/help/en-gb/13-policies/227)
  requires underlying human research and accountable authors. A
  reviewed proof, source and certificates need [appropriate rights
  and licenses](https://about.zenodo.org/policies/). Disclose substantive
  AI use in the record description. AI tools cannot be creators or
  contributors.
* [Software Heritage](https://www.softwareheritage.org/how-to-archive-reference-code/)
  archives public source repositories and their history. Check the
  archived revision and cite its SWHID after ingestion.
* [OEIS](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions_is_Forbidden)
  requires a human author who understands and checks all content.
  Its rules prohibit AI-written full comments, AI replies to editors,
  and automated bulk submissions without permission. Prefer a concise
  human-authored link to a verified proof where relevant. Follow the
  [contribution process](https://oeis.org/wiki/Overview_of_the_contribution_process)
  and the [contributor agreement](https://oeis.org/wiki/The_OEIS_Contributor%27s_License_Agreement).
