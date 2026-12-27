# Four-step returns in 419 bases through 500,001

**English** · [简体中文](four-extension.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Of the 250,000 bases from 250,002 through 500,001, **130** have a growing-word return in four additions. Each has a strict Lychrel number. The [catalogue](bases.md#four-step-extension) gains **122 bases**, including five odd ones. With the [previous interval](four-survey.md) this gives exactly **419 bases** from 2 through 500,001.

We allow any number of nonempty digit blocks $U_i$ with fixed words $X_i$ between and around them. The numerals must be canonical and the identity must hold for all sufficiently large $k$, with $h,m\ge1$. The count concerns existence, including shorter periods that divide four. A base outside the count can still have a different Lychrel trajectory.

```math
W(k)=X_0 U_1^k X_1 \cdots U_m^k X_m,\qquad T_b^4 W(k)=W(k+h).
```

| Growth in four additions | 2–250,001 | 250,002–500,001 | Total |
|---|---:|---:|---:|
| One copy of a digit | 11 | 7 | 18 |
| Two copies of a digit | 62 | 39 | 101 |
| A zero and a maximal digit on opposite sides of a gap | 216 | 84 | 300 |
| Distinct bases | 289 | 130 | **419** |

The three sets are disjoint in this range. The seven single-digit cases already appear in the [one-run results](../results/single_seeds.json). The earlier [standalone base 406898](../results/four_survey.json) reappears with the identical seed. Together these explain all eight overlaps.

## Five new odd bases

| Base | Seed length | Fixed digits at each end | Gap length | Digits inserted |
|---:|---:|---:|---:|---|
| 254603 | 30,234 | 13,233 | 3,768 | 0 and 254602 |
| 311947 | 112,842 | 56,057 | 728 | 0 and 311946 |
| 353219 | 53,284 | 24,980 | 3,324 | 0 and 353218 |
| 423987 | 88,534 | 43,370 | 1,794 | 0 and 423986 |
| 497201 | 28,892 | 14,446 | 0 | 99440 twice |

For the first four, write the seed as $AMB$ in reading order. Four additions replace $M$ by $0M(b-1)$, with $b-1$ denoting one digit. The next four insert the same two digits again, and so on forever. In base 497201 the two new digits instead form a single growing central run. Across the 39 equal-digit cases, 38 use $(b-1)/5$. The exception is base 401626 with digit $26775=(b-1)/15$. The longest seed in this interval has **796,226 digits** in base **480498**.

## What was checked

The [reduction to three cases](four-survey.md) leaves 104,444 single-digit tests, 24,444 double-digit tests and 2,000,000 normalized paired tests in this interval. Two native searches agree on all [125 batches](../results/four_extension.json). The [inverse solver](../scripts/four_inverse.hpp) switches to expanding the smaller frontier after its initial reverse search. It completes whole distance layers. An unfinished search aborts the batch.

Python recovers **25,660,080 digits** from the [compressed residuals](../results/four_extension.txt.xz), recomputes all four phases and checks the interpolation identities and a fixed mismatch in every phase. The [77 exported proof modules](../results/four_extension_lean.json) bind the statements to the 130 actual integers. Lean and Nanoda replayed these proofs and rejected a deliberately damaged proof. The exclusion of other bases uses the reduction and finite C++ searches.

For all 123 examples with two-digit growth, [carry totals](rim-prefix.md) alone recover the radix. The first single-layer interval containing just one integer occurs at depths 35, 36, 37 and 38 for 17, 52, 48 and 6 examples respectively. For [base 497201](../results/rim_extension.json), at depth 38 the scores are $F=-274875419132$ and $K=-1658540$. Substitution in the following inequalities with $n=b-1$ forces $n=497200$.

```math
nK\ge 3F-4,\qquad n(K-2)\le 3F+4.
```

## Reproduce the results

Run the first three checks directly. The last two need the [proof tools](packed-digits.md) and the [native targets](four-survey.md) respectively.

```sh
python3 -B -I scripts/four_survey.py --extension --base 254603
python3 -B -I scripts/four_survey.py --extension
python3 -B -I scripts/rim_radix.py --extension
python3 -B -I scripts/four_survey.py --extension --lean --workers 1
python3 -B -I scripts/four_survey.py --extension --search --workers 1 --cache build/four-extension
```
