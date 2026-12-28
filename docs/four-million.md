# Four-step returns in 595 of the first million bases

**English** · [简体中文](four-million.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Among the million integer bases from 2 through 1,000,001, exactly **595** admit the identity below for every $k\ge0$. Here the words and $h>0$ are fixed, with at least one nonempty repeated block. All 595 bases have strict Lychrel numbers. The other bases could still have Lychrel numbers with a different orbit.

```math
W(k)=X_0U_1^k X_1\cdots U_m^k X_m,\qquad T_b^4 W(k)=W(k+h).
```

| What four additions insert | [2–250,001](four-survey.md) | [250,002–500,001](four-extension.md) | [500,002–1,000,001](../results/four_million.json) | Total |
|---|---:|---:|---:|---:|
| One digit | 11 | 7 | 3 | 21 |
| Two copies of one digit | 62 | 39 | 59 | 160 |
| A zero and a maximal digit, one on each side of a gap | 216 | 84 | 114 | 414 |
| Distinct bases | 289 | 130 | **176** | **595** |

The three classes are disjoint throughout the range. Four bases in the last interval already have entries. The single-digit cases are **671311, 673264 and 893071**, and **732086** is a [previously checked example](../results/four_survey.json). The [172 additions](bases.md#four-steps-through-a-million-bases) include the ten odd bases below.

## Ten new odd bases

| Base | Seed length | Digits at each end | Gap length | Insertions from left to right |
|---:|---:|---:|---:|---|
| 603201 | 5218 | 2609 | 0 | `120640 120640` |
| 705351 | 166734 | 83367 | 0 | `141070 141070` |
| 705883 | 26382 | 12943 | 496 | `0 705882` |
| 744201 | 18812 | 9406 | 0 | `148840 148840` |
| 802801 | 45896 | 22948 | 0 | `374640 374640` |
| 803201 | 9702 | 4851 | 0 | `160640 160640` |
| 811201 | 190750 | 95375 | 0 | `162240 162240` |
| 849201 | 315780 | 157890 | 0 | `169840 169840` |
| 876139 | 99618 | 49503 | 612 | `0 876138` |
| 960739 | 150348 | 74190 | 1968 | `0 960738` |

For example in base 960739, split the seed as $AMB$ with $74190$ digits in each of $A,B$ and $1968$ in $M$. After $4k$ steps there are $k$ zeros just before $M$ and $k$ copies of the single digit 960738 just after $M$. The original $A,M,B$ stay in order. For each of the four phases there is a mismatch in the fixed ends, independent of $k$.

Of the 59 equal pairs, 57 use $(b-1)/5$. The exceptions are $7(b-1)/15$ in base 802801 and $2(b-1)/15$ in base 808426. The longest seed in this interval has **1,806,540 digits** in base **908606**.

## Search and verification

After the [three-case reduction](four-survey.md), the third interval takes 208,888 single-digit tests, 48,888 equal-pair tests and 4,000,000 normalized tests for the two sides. The two C++ searches agree on [all 250 batches](../results/four_million.json). The [product search](../scripts/product_four.hpp) keeps full keys at selected distances. Eviction permits extra visits. The [other search](../scripts/four_orbit.hpp) uses rotations and, where the target set permits it, complements only after enforcing the leading digit. A resource limit leaves a case open until an alternative search resolves it.

Python decodes **86,475,162 digits** from the [compressed residuals](../results/four_million.txt.xz) and checks the growth rules and fixed mismatches. The [146 exported proof modules](../results/four_million_lean.json) refer to the actual integers. Lean and Nanoda checked the 176 positive examples. Both rejected a damaged proof for base 500826. The exclusion of other bases relies on the mathematical reduction and the native searches.

For all 173 two-digit returns, [carry totals](rim-prefix.md) alone recover the base. The first layer at which the interval contains a single integer is 37, 38, 39 or 40 for 16, 73, 78 and 6 examples respectively. In [base 960739](../results/rim_million.json) put $F=549753238900$, $K=1716660$ from layer 39. The following pair of inequalities leaves only $n=960738$ for $n=b-1$.

```math
nK\ge3F-4,\qquad n(K-2)\le3F+4.
```

## Reproduce the third interval

The last two commands require the [proof tools](packed-digits.md) and [native targets](four-survey.md) respectively.

```sh
python3 -B -I scripts/four_survey.py --million --base 603201
python3 -B -I scripts/four_survey.py --million
python3 -B -I scripts/rim_radix.py --million
python3 -B -I scripts/four_survey.py --million --lean --workers 1
python3 -B -I scripts/four_survey.py --million --search --workers 1 --cache build/four-million
```
