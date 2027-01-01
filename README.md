# LychrelF — Find Lychrel Number

**English** · [简体中文](README.zh-CN.md)

**Tab Ye · Preliminary research results**

In which bases can an integer avoid palindromes forever under repeated
reverse-and-add? LychrelF finds such integers, proves why they work, and
studies what still prevents a proof in decimal. Starting from 196 in base 10,
[the first 200 million additions](docs/decimal-checkpoint.md) produce no
palindrome. **Whether 196 ever reaches one remains open.**

[**846 bases**](docs/bases.md) · [Decimal records](#what-can-be-proved-in-decimal) · [Related research](#related-research) · [Results and proofs](docs/results.md) · [Verification](docs/verified/README.md) · [Research guide](docs/README.md) · [Topic index](docs/topics.md)

## A Lychrel number in base 5

**★ Tab Ye · LychrelF.** There is a base-five Lychrel number of **every length from 1,589 digits on**.
Let $u$ be the [first of these two 1,589-digit numbers](results/quinary_heads.txt#L1).
Split the first [1,622-digit word](results/quinary_digits.txt) into $X,M,Y$ of lengths
623, 376 and 623. Let $W_5(k)$ insert $k$ fours and $k$ zeros in the two gaps.
Here $T_b$ means one reverse-and-add in base $b$.

```math
W_5(k)=X\,4^k M\,0^k Y,\qquad
T_5^{69}(u)=W_5(0),\qquad T_5^{22}(W_5(k))=W_5(k+5).
```

The first 69 additions avoid palindromes. Every later phase has a fixed mismatch
in the outer six pairs of digits, however large $k$ becomes.
[Check the proof with a short Python program](docs/quinary.md) or read
[the Lean theorem](formal/QuinaryHeads.lean#L33). The [first time at each length](docs/quinary.md#2-lengths-step-counts-and-the-scope-of-the-result)
is known exactly for this orbit. The global minimum is open.

| What is counted in base 5? | Result |
|---|---|
| [All ancestors of a fixed target](docs/quinary-basin.md) reached by a second [1,592-digit seed](results/quinary_earlier.txt) at step 14 | More than $5.74\times10^{569}$ starts of exactly 1,592 digits. Every positive-time ancestor has 1,592 to 1,597 digits and arrives within 14 steps. |
| [One-step mergers](docs/quinary-fibers.md) for the earlier [1,595-digit example](results/quinary_short.txt) | Its first image has exactly $2^{525}3^{205}5^{153}$ proper ancestors, all strict Lychrel numbers with no predecessor. |
| [Roots and first images](docs/quinary-mass.md) at each input width $D\ge1589$ | More than $3.65^{D-625}$ strict examples have no predecessor. They give more than $2.21^{D-1050}$ distinct first images. Every proper ancestor of each image arrives in one step. |
| [Trajectories that never meet](docs/quinary-orbits.md) | At 3,000 digits, **100,017,707,001,094** by a Lean proof. Twelve paths and a separate finite certificate raise the bound to **100,017,707,237,414**. |
| [Starting palindromes](docs/quinary-palindromes.md) that never produce another palindrome | Examples of 1,619, 1,706 and 2,542 digits, and every length from 1,729 on. |
| [Memory needed to decide membership](docs/lychrel-intersection.md) | At least $2^{\lfloor(D-1745)/12\rfloor}$ states on $D\ge1745$ digits for a deterministic machine reading from left to right. |

## A Lychrel number in base 3

**★ Tab Ye** found this 63-digit ternary seed in LychrelF.
Its value $s$ in decimal is **381698223879930462812214215217**.

```text
100000010001120000000000100002202221112100220121122200120120100
```

Let $R_b(n)$ be the integer obtained by reversing the digits of $n$ in
base $b$ without padding.
One addition gives $T_b(n)=n+R_b(n)$. Start with the [86-digit word](docs/ternary-lychrel.md#1-a-short-proof-from-one-ternary-string)
$W(0)$. To form $W(k)$, insert $k$ zeros after the first seven digits and
$k$ twos before the last seven. The seed $s$ reaches $W(5)$ after 55 additions.
Every further 20 additions insert six more zeros and six more twos.

```math
T_3^{55}(s)=W(5),\qquad T_3^{20}(W(k))=W(k+6)\quad(k\ge 0).
```

The first 55 steps avoid palindromes. In each of the 20 repeating phases,
a fixed pair of opposite digits disagrees for **every** $k$. That mismatch
is what turns the observed pattern into a proof. The seed $s$ is the least
palindrome-free ancestor of $W(5)$. This leaves the global minimum open.

[Elementary proof and short Python check](docs/ternary-lychrel.md) · [Lean statement](docs/verified/catalogue/Seeds11.lean#L32) · [Ancestor calculation](docs/ordinary-ancestry.md)

## Which bases have examples?

**★** marks constructions and results found by **Tab Ye in LychrelF**.
The mark applies to the stated result. Several bases already had other
examples, as detailed in the [comparison with earlier work](docs/bases.md#earlier-work).
The project makes no claim of worldwide priority.

| Base | What LychrelF establishes |
|---|---|
| **3** | ★ The seed above and [infinitely many pairwise disjoint trajectories](docs/ternary-lychrel.md#3-arbitrary-codes-and-distinct-forward-trajectories). |
| **5** | ★ [Eight returning families](docs/quinary.md). The [shortest possible return](docs/word-exterior.md) takes 22 steps, allowing any number of growing words. In base 3 it takes 20. |
| **6** | ★ [Two families indexed by finite words](docs/base6-orbits.md). Codes with a nonzero symbol give infinitely many disjoint trajectories beyond the six previously described. |
| **9** | ★ [At least 394,408,042,824 disjoint trajectories](docs/nine-word.md) from 1,000-digit inputs. Existence in base 9 was known. |
| **13** | ★ [Four two-parameter families](docs/base13-one-run.md) and a classification at the shortest period, 10, for one growing run of a repeated digit. Existence in this base was known. |
| **8762, 22242, 29754, 42626, 63870, 90866** | ★ [Six strict Lychrel numbers](docs/broad-centers.md) with 268,848, 87,664, 129,318, 28,180, 114,802 and 71,686 digits respectively. In each base two disjoint trajectories occur at every width from the one listed. |
| **17666** | ★ [A 33,078-digit strict Lychrel number](docs/center-branches.md) grows by four digits every eight steps. Two disjoint trajectories occur at each width from there on. In base 5954 the same method gives four trajectories from 7,768 digits. |
| **5954** | ★ [Two disjoint trajectories from 6,155 digits](docs/deep-centers.md). Neither start has a predecessor. They enter a family growing by four digits every eight steps after five and nine additions respectively. |
| **1045, 2889** | ★ [Two disjoint trajectories in each odd base](docs/eight-examples.md), starting at 2,646 and 859 digits respectively. Both grow by two digits in eight steps. At 3,000 digits there are at least 2,482 and 109,972 disjoint trajectories. |
| **1446, 1794, 3702** | ★ [The shortest growing-word returns](docs/center-powers.md) take 10, 8 and 8 additions. The three seeds have 464, 4,012 and 5,552 digits. Through base 100,001 exactly 182 bases admit a return in seven steps or fewer. |
| **8, 20, 1045, 2313, 2889, 4501** and nine others | ★ [Exactly 65 bases through 8191](docs/eight-returns.md) admit an eight-step return with any number of growing blocks. Only 15 need all eight steps. |
| **603201, 705351, 705883, 744201, 802801, 803201, 811201, 849201, 876139, 960739** and 162 even bases | ★ [172 additions](docs/bases.md#four-steps-through-a-million-bases). Exactly [595 of the first million bases](docs/four-million.md) admit a growing-word return in four additions. |
| **254603, 311947, 353219, 423987, 497201** and 117 even bases | ★ [122 additions](docs/bases.md#four-step-extension). Exactly [419 bases through 500,001](docs/four-extension.md) admit a growing-word return in four steps. |
| **109803, 144001, 182251, 225003, 229501, 232427, 243201** and 114 even bases | ★ [121 additions](docs/bases.md#four-step-survey), including these seven odd bases. Exactly [289 bases through 250,001](docs/four-survey.md) admit four-step returns by insertion of growing blocks. [Packed digits](docs/packed-digits.md) let both kernels check all 127 starting integers in the new batch. |
| **114, 126, 242, 834** and **668, 1172, 10113, 33473** | ★ [Eight further bases](docs/short-cycles.md). The first four gain four digits in eight steps and each gives two disjoint trajectories. The last four gain two digits in six steps. [Exactly 16 bases through 100,001](docs/six-returns.md) admit six-step returns with any number of growing blocks. |
| **295, 619, 2603, 2993** and others | ★ [125 more bases](docs/bases.md#base-five-and-other-paired-returns) from paired growth, including six with prior examples. Base 295 is the [least base for a seven-step return](docs/word-returns.md). Its two families never meet. |
| **197** | ★ [Binary codes](docs/base197-one-run.md) give $2^m$ disjoint trajectories starting at length $378+470m$ for every $m\ge0$. Six additions grow the middle by three digits. The [516-digit and 716-digit seeds](docs/triple-197.md) grow a nonconstant triple. At 3,000 digits the two types together give at least **3,432,428** disjoint trajectories. |
| **426, 802, 2313, 21387, 95660** and others | ★ [62 additional bases](docs/bases.md#additional-kernel-checked-seeds), including 33 odd bases. With one growing run, the [least bases for returns in eight, nine and ten steps](docs/return-minima.md) are **426, 3921 and 13** respectively. |
| **15718074, 134216195, 146866329** | ★ Only these three bases up to one billion admit a [nine-step one-run return that gains one digit](results/nine_census.json). The seeds have 24,030, 238 and 22,362 digits respectively. |
| **2076, 3921, 4501, 9213** and others | ★ The [original one-run catalogue](docs/ordinary-one-run-families.md) covers **200 bases** including 4, 13 and 197. Among bases up to one billion, [exactly 148](docs/lifted-one-overflow.md) admit a three-step return of this type. The smallest is 3921. |
| **950, 1010, 1106, 1286, 1502, 1538, 1634, 2906, 27026, 4073906** | ★ [Four-step constructions](docs/bases.md#four-step-constructions) with explicit seeds. The [base-4073906 seed](docs/base4073906-shell-family.md) has **1,583,958 digits**. |
| **Every power of two** | For $b=2^m$ with $m\ge1$, the [five-digit seed](docs/power-entrance.md) $b^4+b^3-2$ works. LychrelF proves its exact length growth and counts all ancestors of its second iterate. |
| **2, 4, 8, 9, 11, 16, 17, 26, 50, 98, 146** | [Reference examples](docs/reference-proofs.md), [paired returns](docs/paired-periods.md) and [four-step families](docs/extended-base-shell-families.md) in bases with earlier constructions. ★ In base 146, an [asymmetric construction](docs/base146-context-shell-families.md) gives a further two-parameter family. |

The [index](docs/bases.md) counts each base once. Lean and Nanoda checked an
explicit seed in **846 bases, including 147 odd bases**. The
power-of-two theorem covers infinitely many more. The [credits](docs/bases.md#earlier-work)
include earlier examples in **20, 77, 235, 306, 390 and 467**.

[VanLandingham's convention](docs/positive-steps.md) tests after the first
addition. The strict convention also tests the starting number. Every indexed
seed passes both. In base four, $255=3333_4$ is the least positive-time
example. The strict minimum is **290 or 318**. The [4,194,304-step check](docs/verified/appendix-290/README.md)
of 290 leaves that question open.

## How often can both ends of a number return?

**★ Tab Ye · LychrelF.** In base seven, among the first 42 additions, both
ends can agree again to 3,161 digits each exactly at multiples of **2 or 3**.
[One fewer digit](docs/seven-matches.md) lets 41 steps work too. Yet no
[return in which every repeated word grows](docs/seven-returns.md) works
in those 42 steps. The existence of a base-seven Lychrel number remains open.

The [general criterion](docs/end-recurrence.md) turns arbitrarily long
end matches into as many successive matches as we prescribe. In decimal a
6,116-digit number keeps the same first and last 1,029 digits every
11 steps through step 11,000 without hitting a palindrome. The formula
uses up part of the middle each round.

## What can be proved in decimal?

### What we know about 196

- **The orbit of 196.** [Two independent calculations](docs/decimal-checkpoint.md) exclude palindromes through **200,000,000 additions**, reaching 82,782,773 digits. The longest match at the two ends is 43 pairs, attained only at steps 21,917,038 and 105,958,266. At step 120,461,000 a [separate certificate](docs/decimal-chain.md) uses only 104 sums to [exclude another 599 steps](docs/decimal-refine.md) for any middle. If $g$ is the number of digits gained by step $t$, then $2g>t$ holds [only at step 9](docs/verified/appendix-orbit/README.md#the-196-orbit). Whether 196 ever hits remains open.
- **How many other starts avoid palindromes for 200 million steps?** A [transfer at step 62,000,000](docs/decimal-bridge.md) gives at least $2.6\times10^{15794460}$ starts of 25,662,450 digits with no positive predecessor. Among all starts of that length avoiding palindromes from time zero through step 200,000,000, at most a fraction $10^{-3382904}$ have a predecessor.
- **When do the outer sums settle the question?** For a fixed integer, read its full opposite sums and then pad with zeros. [Lean proves a dichotomy](docs/decimal-horizon.md). The earliest possible palindrome over all completions either stabilizes at the original first hit or grows without bound. For 196, avoiding palindromes forever is equivalent to ruling out the first $1+\lfloor5(d-6)/3\rfloor$ steps for every completion at every depth $d\ge6$.
- **How much zero padding does 196 need?** Place any finite middle between copies of `196`, with $k$ zeros on each side of the middle. For this family, [the smallest padding](docs/decimal-padded.md) protecting all of steps 1 through 139 is **24 per side**. With 23, a 22-digit middle gives a palindrome on step 105.
- **An arbitrary middle.** At each length $33333340+r$, [this construction](docs/decimal-guard.md) gives $56\cdot10^r$ inputs matching the growth and first unequal pair of 196 at every step through **100,733,730 additions**. [A certificate using 75 sums](docs/decimal-reach.md) adds 13 steps. These inputs and 196 avoid palindromes for **100,733,743 additions** and satisfy $254H(n,t)\le\max(0,23(t-100733743)+1011)$.
- **More starts with the same guarantee.** For every $r\ge0$, the [three-step construction](docs/decimal-pell-lift.md) gives $3\cdot10^{18027210+r}$ starts of $33333340+r$ digits avoiding palindromes through step 100,733,743. The [nine-step construction](docs/decimal-nine-open.md) raises this lower bound to $10^{20499994+r}$. Both exclude initial palindromes.

### First palindrome times

- **A typical input.** For a uniform $D$-digit integer the probability of a palindrome through $4\log_{10}D$ additions [tends to zero](docs/decimal-samples.md). At one million digits, the probability through step 12 is at most $2^{-15}$. The logarithm is taken of the digit count.
- **How long can the ends alone exclude palindromes?** The largest minimum waiting times for [four pairs](docs/decimal-delay.md), [five pairs](docs/decimal-quints.md) and [six pairs](docs/decimal-six.md) are **22, 30 and 39 additions**. Among all 44,569,782 six-pair words, exactly four require 39. Lean proves these four. The shortest witnesses have 18 digits. For the three sums $7,18,7$ the first nine additions are safe and `196196` hits on step ten.
- **Seven pairs.** Of the 846,825,858 possible outer sum strings, [exactly ten](docs/decimal-seven-pairs.md) rule out all of the first 46 additions. Every string allows a palindrome by step **47**. For each of the ten, step 47 is attainable at [every width from 61 onward](docs/decimal-separated.md). For example `6000099000369962959` first hits on step 47.
- **228 more steps per 32 pairs.** For each depth $d\ge73$, [a prescribed word of opposite sums](docs/decimal-wave.md) protects every finite middle through $\lfloor57d/8\rfloor-48$ additions. This gives at least $7d$ additions for $d\ge384$. At 400 digits, over $4.45\times10^{127}$ starts avoid palindromes through step **1,378**.
- **A prediction can be arbitrarily early.** Even after checking more digit pairs and enforcing both carry rules, the model can still predict step 7 when every real completion is safe for as long as prescribed. [Lean proves the unbounded error](docs/decimal-gap.md). A [count of compatible blocks](docs/decimal-gap-blocks.md) gives 132 interchangeable blocks of length 14.
- **Strings of nines.** From $D\ge4$ nines, [any later palindrome](docs/maximal-repdigits.md) requires at least $2D+10000$ additions. For 999 the exact wait is 16.

### Repeated visits to palindromes

Keep adding after each palindrome. Each column gives the earliest possible
time of that visit over all positive inputs. Different columns can have
different [record holders](docs/verified/appendix-middle/README.md).

| Visit | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | **12** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Count from step 1 | 1 | 2 | 3 | 4 | 6 | 8 | 10 | 11 | 12 | 16 | 18 | **53** |
| Include step 0 | 0 | 1 | 2 | 3 | 5 | 7 | 9 | 10 | 11 | 15 | 17 | **52** |

- **Twelfth visit.** The [exact criterion](docs/verified/appendix-exact/README.md) concerns the first term tested. It must be a palindrome made of copies of `10001` separated by 19 or at least 21 zeros. A gap of 20 fails. A single copy works, as in `10000 → 10001`.
- **Thirteenth visit.** At least **106** additions are needed. Every [105 consecutive terms](docs/decimal-window.md) contain at most 12 palindromes. Whether step 106 is attainable remains open.
- **Frequency.** If $H(n,t)$ counts palindromes among the first $t$ outputs, the [uniform bound](docs/decimal-frequency.md) is $254H(n,t)\le23t+2380$. Including the initial value changes the constant to 2403. Both are sharp. The long-run upper density is strictly below the earlier $1/11$. Two C++ programs check the finite graphs. Lean checks the counting argument and the equality examples.
- **When do palindromes occur?** Among the [9,360 possible 19-step records](docs/decimal-language.md), only one has eleven visits. The input 10000 realizes it. The number of records of any length $t$ is at most $1000(1.500548737809)^{t-12}$, with equality only at $t=12$.
- **A sharp change at step 29.** If an addition at [step 29 or later](docs/decimal-dawn.md) gains a digit and gives a palindrome, it begins with `121000`. Starting there, three consecutive palindromes are followed by at least 22 misses. The same step starts a fixed 35-bit growth record.
- **Gaps between growing palindromes.** [Two such hits](docs/decimal-growing.md) are at least 101 steps apart, or 121 if the first is at step 29 or later. From a hit, at most 44 bits can follow the 53-step pattern A and 17 can follow B. The two maxima drop to 10 from step 29 on.

### Which integers share a future?

Here a **root** is a positive integer with no positive predecessor. Two starts that merge share every subsequent term. Their earlier palindrome tests have to be checked separately.

- **Parents of a common target.** At step 10,000,001 from 196, over $2\times10^{1369022}$ different inputs lead to the same term in one step and have no predecessor of their own. Each is Lychrel exactly when 196 is. The [count and sharp Fibonacci bound](docs/decimal-ancestry.md) distinguish inputs from the paths leading to them.
- **Sharp two-step maximum.** If the first addition gains a digit, at most $9\cdot11^m$ starts of width $w$ can [share one second image](docs/decimal-keys.md), where $m=\lfloor w/2\rfloor-1$ and $w\ge2$. At width 100,001 we attain the bound, prove avoidance at steps 1 through 135,540 and check it through one million.
- **All two-step sources near 196.** The number of positive integers reaching $T^{100000002}(196)$ in two steps has [19,246,204 decimal digits](docs/decimal-lineage.md). All are nonpalindromes. The proportion with a parent is below $10^{-14430258}$. Their shared future is still open.
- **Three additions.** A [formula using Pell numbers](docs/decimal-pell.md) counts every positive integer reaching $7436(10^{n+4}+1)$ in three steps. For `7436007436` there are exactly 776 such starts, 56 with nine digits and 720 with ten.
- **Two copies of 196.** For each $L\ge41$, at least $10^{\lfloor121L/200\rfloor-8}$ starts with $L$ digits [merge on step nine](docs/decimal-nine.md) with $196(10^d+1)$, where $d=L-3-(L\bmod2)$. The palindrome tests agree at **all** times, including before the merger.
- **A large family of roots merging after nine steps.** At 1,000 digits, at least $2.6\times10^{607}$ [roots](docs/decimal-moment.md) share every palindrome time of $196(10^{997}+1)$. Among all starts that merge by step nine without an earlier palindrome, the proportion with a predecessor is at most $10^{-126}$.
- **When do the middle digits rule out every predecessor?** [Exactly 512 triples](docs/decimal-obstruction.md) including `002` guarantee a nonpalindromic root for any two flanks of equal length. At nine digits **995,156,286** middles work. Whenever the test fails, some completion has a predecessor with at most three digits added on each side. The word `9000` needs all three.
- **All roots one step from a checkpoint.** About $3.850446\times10^{13361470}$ nonpalindromic roots [reach the 100,000,001st term after 196](docs/decimal-middle-roots.md) in one addition. Each avoids palindromes for at least 100,000,000 additions. With just 9,250,000 prescribed outer sums, the fraction of splits having a predecessor is below $1/10^{5877682}$ for every fixed middle.
- **How many predecessors are themselves reachable?** Among at most $2^k$ predecessors of any decimal integer, at most $F_{k+2}$ [have predecessors of their own](docs/decimal-proportion.md). The Fibonacci bound covers both widths together and has the optimal power exponent $\log_2((1+\sqrt5)/2)$.
- **Exactly when must almost every start be a root?** At $2n+2$ or $2n+3$ digits, a class selected by its future has [a uniformly vanishing nonroot fraction](docs/decimal-threshold.md) precisely when the required size grows faster than $2^n n^k$ for every fixed $k$. The counterexamples contain no initial palindromes.
- **An exact maximum at every decimal width.** A 20-digit target can have at most **290** distinct parents with predecessors of their own. This is attained. The [general formula](docs/decimal-parents.md) allows both earlier widths to vary and explains a correction at 9, 15, 21, … digits.
- **Roots in every long interval.** For every positive seed and every sufficiently long interval of $L$ consecutive indices, at least $2^{cL^\alpha}$ distinct nonpalindromic roots [enter one common term in a single step](docs/decimal-envelope.md), with $\alpha=\log(10/3)/\log(1000/153)\approx0.641326$ and $c>0$. The integer recurrence improves [5/8](docs/decimal-renewal.md), [12/19](docs/decimal-radii.md) and [25/39](docs/decimal-lifespan.md). Compare the [square-root bound](docs/decimal-roots.md) at short lengths. If a decimal Lychrel number exists, infinitely many such roots avoid palindromes even from time zero.

### Reading the orbit from the width

- **Reading digits from widths.** [Nine consecutive growth bits](docs/decimal-gauge.md) determine the sum of the first and last digits. Exactly 142 nine-bit words occur. Growth, the sum and each end digit have the same eventual periods, if any.
- **Ruling out a palindrome from widths.** Of [208 ten-step growth records](docs/decimal-outlook.md), 140 exclude a palindromic first output and 68 allow both outcomes. A palindrome with a width gain forces the record `1000101010`.
- **Short periods of growth.** Over [41 or more additions](docs/decimal-short-period.md), a least growth period at most 10 must be 2, 4, 7 or 9. The start `100000019084039` keeps least period 5 for exactly 40 additions. Six finite maxima and the restriction on periodic tails are proved in Lean.
- **Growth cannot force a visit.** [Any finite growth record](docs/decimal-echo.md) can be reproduced without a single palindrome, even at time zero. Another start of the same width duplicates every original visit. Both copy the entire reference at both ends.
- **No permanent short spatial period.** In every base $b\ge3$, [infinitely many terms](docs/decimal-spatial.md) have an opposite-sum string of least period greater than half the width. In decimal, two starts differing by $d>0$ digits must stop agreeing on the full shorter sum string by addition $4d$.
- **Growth alone can rule out a palindrome.** If 945 consecutive additions follow the [53-step growth cycle](docs/decimal-exclusion.md) in any phase, the 473rd output in that interval cannot be a palindrome. Each mismatch affects at most 110 tests. An infinite run would give a decimal Lychrel number on its tail. No such infinite run is known here.
- **Periodic growth.** [Two independent searches](docs/decimal-periods.md) exclude least period 32 from 26,114 additions on. For eventual least periods through 53, the tests leave 651 growth blocks and at most 338 that could allow arbitrarily late palindromes.
- **Growth near one half.** If a repeated block has equally many gains and flat steps or just one extra flat step, [the tail avoids palindromes](docs/decimal-deficit.md) for any period length. Without any repetition assumption, a palindrome at output 121 forces at least two of six specified transitions within 263 steps. If flat steps minus gains over the first $t$ steps stay below a fixed ceiling at infinitely many times, growth eventually alternates.
- **Two extra flat steps per turn.** For a repeated growth block of length $p\ge54$ with exactly two more zeros than ones, [infinitely many visits](docs/decimal-pairs.md) require a multiple of eight at least 96. Three positions per turn remain possible and at most one can be marked in each group. For period 18, late hits are at least 288 steps apart.
- **Growth and visits together.** If $g$ is the number of digits gained and $H$ counts palindromic outputs, [Lean proves](docs/decimal-trade.md) $H+2g\le t+5$ after $t$ steps. Counting the start changes 5 to 6. Both are sharp. For 196, $H+2g<t$ from step 11 onward.
- **Growth near one quarter.** If $4g_t-t$ is bounded above along any unbounded sequence of times, [the growth bits must eventually repeat](docs/decimal-quarter.md) `0001` up to rotation. Otherwise $4g_t-t$ tends to positive infinity. For a repeating block of length $p$ with $g$ gains, $4g-p=1$ is impossible and $4g-p=2$ forces alternation.
- **Visits near the slowest growth rate.** If the mean width gain tends to $1/4$, the [upper limit of the palindrome fraction](docs/decimal-recurrence.md) is at most $1/156$, including along subsequences. A finite test gives spacing at least 156 on the interior of a repeated `0001` pattern. Lean checks the counting argument assuming the finite bounds.

### The 53-step return and the missing infinite extension

- **Repeating ends.** For $1\le p\le52$, matches of 21,145 digits at each end are possible exactly when 8, 11 or 12 divides $p$. A [42,340-digit input](results/decimal_21144.txt) recovers 21,144 at step 34. The [sharp bounds for each spacing](docs/decimal-exterior.md) include 260, 552, 1,300 and 1,742 at steps 49 to 52. Even for just nine opposite digit sums the same tuple cannot recur in fewer than eight steps.
- **Every 53 steps.** A [110,299-digit start](results/decimal_55143.txt) recovers **55,143 digits at each end** after 53 additions. The first and last 10,000 digits return for 4,785 consecutive rounds. Even [replacing the middle](docs/decimal-53-record.md) by any digit string guarantees 4,576 rounds at this depth and no palindrome through step **296,022**.
- **Short middles.** Across two collections of ends with at least three digits on each side, [124 starts with four middle digits](docs/decimal-centers.md) attain the minimum for two consecutive 53-step returns. Three returns require at least eight middle digits. [All 3,946 exact digit matches](docs/decimal-fibre.md) meet after three additions.
- **Longest path to that meeting point.** Only four of the 3,946 starts have a parent. Allowing arbitrary ends, an [87,250-digit input reaches the same target in eleven steps](docs/decimal-history.md). No longer path exists. The proof gives a family at every even width from 134 on with the same depth progression.
- **Two full returns and a sharp limit.** At steps 53 and 106 the same [110,310-digit integer](results/decimal_55143_twice.txt) recovers 55,143 digits at each end. For these prescribed ends [no middle gives a third return](docs/decimal-laps.md). The [exact width classification](docs/decimal-widths.md) admits 24 and 25 digits in the middle, excludes 26 and admits every length from 27.
- **A sharp limit at every phase.** The [53-step exterior](docs/decimal-seam53.md) can match at every addition for 130 steps from the original phase and 135 at best. With one 110,298-digit input, six more columns support infinitely many marked histories. Seven are impossible. The actual orbit first departs at addition 32.
- **100 million steps from 196.** [Two CUDA programs](docs/decimal-100m.md) agree at every step through 100,000,000 additions. No palindrome occurs. Keeping 134,171 digits at each end rules out another **733,730 steps**. A separate [99,236-digit input](results/decimal_49618.txt) gains exactly 21 digits at its centre in 53 steps. For a specified prefix of 15 pair sums, Lean proves that the first three sums distinguish the time modulo 53 through step 55.
- **The 53-step carry obstruction.** An [integer projection and a modulo-eight path](docs/decimal-projection.md) test a column even between nonperiodic boundaries. Two 202-digit inputs differ at times 51 and 104 in their neutral readings. [Lean verifies the index](docs/decimal-synthetic.md) $A-B$ of the submodule generated by this difference and derives the limit of the normalized cuts under explicit ATG, SAC and integration hypotheses.
- **From finite tests to an infinite orbit.** [Arbitrarily long marked rectangles](docs/decimal-extension.md) suffice if the inputs have a common width bound. For the 53-step schedule each block forces 21 new independent low carry histories. A 378-digit example passes 19 complete blocks and leaves the schedule at addition 1,034. No bounded family of arbitrarily long tests has been found.

### What the carries determine

- **Observing every second carry boundary.** Matching [nine consecutive observations](docs/decimal-strip.md) from both ends through the middle determines the whole orbit from step two. Six suffice if the first addition gains a digit. Both limits are sharp. At step 100 million from 196 there are [7,240,528 independent changes](docs/decimal-grid.md) giving $2^{7{,}240{,}528}$ different first images, all merging at the very next step.
- **Six-step windows recognize the whole orbit.** With a boundary after every column, [five observations determine a pair sum and six check overlapping windows](docs/decimal-panel.md). Both lengths are sharp. With the initial sums, edges and growth conditions, a nonaligned cut in each row is equivalent to avoiding palindromes at all positive times.
- **Ten readings in one integer.** Over 106 additions the old congruence can miss [up to 2,048 distinct histories](docs/decimal-hidden.md) in the growth flip model. A [single 1,850-digit input](docs/decimal-packed.md) realizes ten of them. Reordering and repeating pieces gives $10^r$ distinct images through step 106 at starting width $494+444r$.
- **A fixed neutral cut.** When the cutoff between two adjacent columns keeps the specified carry relation, [the exterior sums determine all later readings](docs/decimal-lock.md) while it lasts. For the two 202-digit examples the sharp durations at depths 79, 80 and 81 are 106, 108 and 110 additions. A particular [eight-step record](docs/decimal-reset.md) forces the next pair to sum to nine.
- **Recovering a digit sum.** [At any initial width](docs/decimal-padding.md), if the first sum is still different from nine, [17 consecutive growth and carry readings](docs/decimal-seventeen.md) at a neutral cut determine the initial sum. Sixteen can fail even at two cuts in one 214-digit integer.
- **How many low carry records survive?** For a 53-step block, the number of local records allowing the first sum to avoid nine drops from 746,165,704 with one column to 1,464,850 with four. [A transfer matrix and SAC II](docs/decimal-entropy.md) give an asymptotic rate of 17.573188890 bits per block at four columns.
- **Seven columns separate carry records.** [One circle point](docs/decimal-coding.md) can be read from either side of the first column. With six columns, [exactly four points](docs/decimal-collision.md) have two distinct one-sided records. Seven columns distinguish them all. The two periodic low records [force a sum of nine](docs/decimal-forcing.md) within 200 and 54 steps at widths 13 and 7, respectively.
- **One bit changes the long-term picture.** [Two 53-step records](docs/decimal-switch.md) differing in one bit can be concatenated arbitrarily on a strip of 12 columns. With 13 columns a two-sided record can switch only once, in one direction. With 14 columns the sharp local limit is 263 additions. ATG detects a drop in the rate while the SAC length of the module generated by finite changes stays constant.
- **Finding the phase from the high carry.** In the same 53-step cycle with the first sum avoiding nine, [seven columns force every eventual period](docs/decimal-alignment.md) of the flat-step high bits to be divisible by 32. At seven and eight columns, respectively, 288 and 64 two-sided records have two possible phases. At nine columns the phase is unique.
- **Recovering the phase without seeing growth.** If the first sum inside the neutral cut still avoids nine and growth follows the cycle above, [68 low carries determine the starting phase](docs/decimal-timing.md). Two 130-digit integers at the same cut agree for 67 readings. The least eventual periods of the low and high records are then $53p$ and $32p$ for the same $p$, if the conditions persist.

### Recognizing a phase and testing growth cycles

- **Seven growth patterns.** When 2,655 opposite sums return within 53 additions, [four sums](docs/decimal-identify.md) read at any single time identify both the pattern and the phase. A return of 2,654 sums can follow an eighth pattern.
- **Reading a growth cycle.** For full cycles of the growth patterns behind the 8-, 11- and 12-step constructions, [three outer digit sums](docs/decimal-phase.md) determine the pattern and its exact phase. Two can fail even with matching digits. When width gains alternate, the three sums follow an eight-step cycle and exclude a palindrome at every positive step of the return.
- **Nine short growth patterns.** With 18 earlier and 62 later additions, [a Lean-verified table](docs/decimal-compass.md) identifies the pattern and phase from three opposite digit sums. Two sums can fail even when both ends agree digit by digit through the second pair.
- **Which palindromes could recur?** For a run of at least 492 additions of least growth period at most 15, an interior palindrome must begin with [one of five prefixes](docs/decimal-templates.md). Its first digit fixes the growth pattern and phase. The visit needs 118 earlier and 236 later additions.
- **Checking once every six steps.** A [Lean-verified table](docs/decimal-sampling.md) gives sharp sampling gaps of 5, 6 and 7 for recovering labels, excluding palindromes and predicting the endpoint. A ◆ label followed by a listed term in every six consecutive steps would give a decimal Lychrel number. The infinite hypothesis remains open.
- **Twelve steps between ◆ observations.** If both endpoints have one of the 26 ◆ labels and the gaps are at most 12, [the starting label](docs/decimal-diamonds.md) leaves at most one possible palindrome, at step 4, 8, 9 or 10. All four cases occur. Lean also verifies the growth prediction and its failure at gap 13.
- **Alternating gains.** If growth and no growth alternate for at least nine additions, [at most three outputs](docs/decimal-alternation.md) can be palindromes, all within the last seven steps. The start `157` attains both bounds. All 114 patterns of visits through nine steps are attainable at every width from 19.
- **Growing words.** A deep end match through step 47 already [repeats at intervals of 8, 11 or 12](docs/decimal-circuits.md) on the outermost 3,429 pairs. No return built from any number of growing words works in 47 or fewer additions.
- **A palindrome between matching ends.** A match of [28 opposite digit sums](docs/decimal-palindrome.md) excludes every palindrome from start to finish for up to 50 steps. Through 60 steps the sharp cutoff is [29 pairs](docs/decimal-51.md). At 51 steps a palindrome is possible with 28 matching digits at each end for every length from 67. There are **560,034** such 67-digit starts. At 27 pairs the [40-step family](docs/decimal-spacing.md) starts at 63 digits.
- **Four matches, one palindrome.** Through step 64 the sharp cutoff rises to [38 pairs](docs/decimal-four.md). From 100 digits onwards, the ends can agree for 37 digits in all four comparisons at times $i$ and $i+62$ for $i=0,1,2,3$, sharing the palindrome at step 55. With just one comparison, **136,135,300,860** starts have the minimum 99 digits.

### How long can the same ends return?

- **Every eight steps.** Checking both original halves gives sharp limits of [10 consecutive returns for even widths and 18 for odd widths](docs/decimal-insertions.md), ignoring a lone central digit. From 386 digits on, even widths admit exactly 560 four-digit central insertions. At 400 digits, [tracking four more pairs](docs/decimal-tails.md) guarantees more than $1.36\times10^{171}$ inputs through step **914** without a palindrome. Over $4.23\times10^{170}$ of them are protected through step **1,022**.
- **Multiplying by ten.** [All solutions](docs/decimal-tenfold.md) of $T^j(x)=10x$ have $j=1$ or $j=2$. The smallest two-step start is `11350458864954`. All 693,388,850 such 200-digit starts, and [the entire two-step family at any width](docs/tenfold-steps.md), avoid palindromes through step 100. The combined [maximum cut rank at 200 digits](docs/tenfold-rank.md) drops from 218,922,995,835,248,557,876 to 18 when read in outside pairs.
- **Other short spacings.** [Checking both halves through step 12](docs/decimal-halves.md) gives just 2,820 starts at spacing eleven, all at most 115 digits long. At spacing twelve there are 39 infinite families. From 136 digits on, even widths admit a match exactly at lengths congruent to 2 modulo 6. The unique solution inserts `747`.
- **How long can the same ends return?** At spacing eleven and depth $d\ge58$, the [shortest initial middles](docs/decimal-lifetime.md) for one to three returns are **2, 6 and 15 digits**. A [fourth return](docs/decimal-neutral.md) requires **25 digits**. At each such depth exactly **94,335,495,936** integers attain that last minimum with literal matches. The [last four rounds](docs/decimal-terminal.md) force $r\ge4R+9$ for $R\ge4$, with strict inequality after round four.
- **How few pairs suffice?** At spacing eleven, even [54 pairs](docs/decimal-watch.md) cannot keep returning forever. The sharp bound is $4R\le r+25$ there and $4R\le r+3$ for 55 to 57 pairs. The first bound is attained only at **139 digits and 14 rounds**, with **44,356,146,312,344** starting integers matching digit for digit.
- **Fixed depth every twelve steps.** For [nine returns of 71 pairs](docs/decimal-fixed.md), the shortest start has **160 digits** for sums and **161** for literal digits. A single pair changes from $(6,4)$ to $(5,5)$, keeping its sum.
- **Five neutral returns.** For fixed depth $d\ge71$ and spacing twelve, the [shortest neutral middles](docs/decimal-fifth.md) for one through five rounds have **2, 7, 13, 19, 25** digits. At five rounds **329,455,106,538** starts attain the minimum at each depth.
- **Changing the depth.** Compare consecutive terms twelve steps apart, matching at least [71 pairs](docs/decimal-tracking.md) at each comparison. For one through seven comparisons, the [smallest possible maximum gap](docs/decimal-caps.md) is **0, 4, 10, 16, 21, 24, 29** digits respectively. The optimal widths for seven comparisons are exactly $161+6k$. At 161 digits, **27,964,452** starts attain the optimum with literal matches.
- **Can the depth keep growing?** With at least 71 pairs returning every twelve steps, even occasional peaks must [stay bounded](docs/decimal-ceiling.md) on one infinite orbit. In the nine-pair type with $R\ge4$ rounds starting at width $w$, the least and greatest depths $a,b$ satisfy [the sharp inequality](docs/decimal-peaks.md) $5b+a+8\le3w$. Infinite returns at fixed depth remain open.

## Related research

How many trajectories stay separate forever? In decimal, `56` and `65`
[merge at the palindrome `121`](docs/verified/appendix-hit/README.md) after just one step. In base six the
[counting proof](docs/formal-suite.md#certified-counts-at-the-same-length)
constructs **2,149,991,425 pairwise disjoint Lychrel trajectories** from
200-digit starts. Even at different step numbers, two of them never meet.

| Question | What the search led to |
|---|---|
| Can one construction produce many disjoint trajectories? | A [choice of two extensions](docs/switch-codes.md) works on 178 verified returns in 148 bases. For every power-of-two base it gives at least **267,347,509,271** trajectories at 200 digits. |
| Can centers of different lengths be combined? | [Mixing four choices](docs/mixed-centers.md) in base 5954 gives at least **495,349,473,100** disjoint trajectories at 40,000 digits. In base 126 two choices give **171,022** trajectories at 1,000 digits. |
| Can we predict exactly when two trajectories meet? | In every power-of-two base, [moving cuts](docs/power-cuts.md) give [an exact test and first meeting time](docs/cut-meetings.md). At 200 digits this family has [**5,247,838,801,737,110,643 disjoint classes**](docs/cut-counts.md). Lean verifies the class count and the latest possible meeting. |
| Can one equality prove infinite avoidance? | In base $b=2^r$, a $D$-digit $x$ with $D\ge4$ passes the [affine test](docs/slow-returns.md) if $T^{2r+2}(x)=bx+(b^2-1)b^{D-1}$. At 200 digits this gives over $1.88\times10^{23}$ [disjoint binary trajectories](docs/slow-graph.md) and over $1.42\times10^{20}$ in **each** such larger base. [The first seven tests](docs/slow-rings.md) give exactly this same set of starts. |
| Which binary trajectories grow by one bit every two steps up to bounded error? | ★ [Exactly those that reach the four-step test](docs/binary-rate.md). Every infinite wait has [least eventual period two after stripping](docs/half-cycles.md). Among 44-bit inputs, **68,328,114,187** keep the alternating overflow pattern from the start. A [finite guarantee](docs/half-limits.md) needs at most 292,133 pairs at that width. |
| In base four, how fast do the outer digits settle? | ★ Under the repeating `001` width schedule, the [first layer](docs/quad-delay.md) of `3…0` inside `10…00` appears by round **9**. The [next two](docs/quad-layers.md) appear by rounds **11 and 14**. All three bounds are sharp, with shortest examples of 32, 38 and 48 digits. The [next four deadlines](docs/quad-sweeps.md) are **16, 18, 20 and 22**, all attained by the same 48-digit start. Every 22 rounds add at least seven layers. |
| How much of the sixteen-bit binary range is settled? | ★ [Four inputs determine the remaining 237](docs/binary-frontier.md). Among 1–65,535, exactly 39,256 are known to hit a palindrome at a positive step and 26,042 have certificates of permanent avoidance from step one. |
| Can a finite test certify a whole orbit in an unknown base? | [Two equal delays](docs/shift-rigidity.md) for two successive multiplications by the base force a power-of-two base and a strict Lychrel number. In base $b=2^r$, [one shift](docs/shift-certificate.md) after $r+1$ additions already suffices. Lean proves the classification and counts. |
| How soon can a shift lead to a palindrome? | After a one-step shift in base $b\ge3$, the [earliest possible palindrome](docs/one-shift.md) occurs at step $1+\lfloor\log_2 b\rfloor$. The [multiplier formula](docs/shift-duration.md) lasts at most one more step. In base $2^q-1$ the [only shift delays](docs/mersenne-shifts.md) are 1 and $q$. A [palindromic input](docs/pal-shift.md) forces a power-of-two base. |
| How long can palindromes persist before a shift? | A [nine-digit construction](docs/visit-chain.md) gives any prescribed positive run length as the base varies. In bases through one million, [65 bases admit an intermediate palindrome](docs/shift-visits.md) from a nonpalindromic start. The census gives all 69 nonempty schedules and their exact widths. |
| Can we infer the base from carries alone? | For any shift $T_b^p(x)=bx$, $p\ge2$, the [carry record determines both the base and the input](docs/carry-inversion.md). The [all-base search](docs/carry-census.md) gives 3,523 nonpalindromic starts in 296 bases. Requiring no palindrome before the shift gives [one shortest word](docs/short-shifts.md) of six digits in base $2^p-1$ for every delay. With a nonzero units digit, [every width from seven on](docs/nonzero-shifts.md) works in one base per delay. |
| How many carry counts identify a base? | ★ In alternating returns, [four counts per layer](docs/rim-radix.md) identify a radix of $k$ bits after at most [two layers per bit plus two](docs/rim-prefix.md). In [bases 126 and 127](docs/rim-neighbors.md), 28-digit inputs give identical records through 13 layers. |
| What if growths are unevenly spaced? | ★ [Five layers of carries](docs/cadence-radix.md) identify base 13 among bases up to ten billion. [Two methods](docs/cadence-spacing.md) recover all 261 records in 248 bases. For any growing words, a fixed period and two bounded outer ends allow [only finitely many bases](docs/cadence-limit.md), even with arbitrarily long middle gaps. |
| How close can bases with the same carries be? | ★ For $d$ shared layers the [sharp lower bound](docs/primitive-spacing.md) is $3^d$ when the positive gaps between growths have no shorter period and at least one exceeds one step. [A pair at every depth](docs/spacing-construction.md) includes bases 101 and 182 at four layers. |
| What if the same growth schedule repeats? | ★ With $s\ge2$ ordinary additions per growth, the [smallest gap](docs/uniform-spacing.md) for $d$ shared layers is $(2^s-1)^d$ for **any number of rounds**. Requiring the [records to vary](docs/uniform-varying.md) gives a different minimum, including the exceptional pair **71 and 92**. |
| What can half the digits tell us? | In [three infinite families of bases](docs/shift-languages.md), either half determines each shift solution. In one family the counts follow [Fibonacci and Lucas numbers](docs/shift-rank.md) with periodic corrections. [Complementary blocks](docs/complement-packets.md) preserve every palindrome time before a shift in **any base**. |
| Can three additions prove that a palindrome never returns? | [Yes in binary if the result is eight times the start](docs/triple-pal.md). Lean classifies every such palindrome. At 200 bits **20,659,429,692,245** of them give mutually disjoint trajectories under the positive-step definition. |
| How long can a string of palindromes last? | ★ [Exact maxima for every base](docs/pal-chains.md), including 4 in decimal, 5 in ternary and 8 in base seven. In binary [every other term can be a palindrome four times](docs/pal-spacing.md), with 355,578,467,742 such starts at 200 bits. |
| Which inputs give a palindrome after one addition? | ★ [A digit criterion and exact counts](docs/pal-landings.md). Exactly 52,488 ten-digit decimal inputs reach an eleven-digit palindrome. They produce only 16 different results. |
| Can two unequal growing words have unrelated periods? | If the longer word varies, [its least period and the shorter word’s length must share a factor](docs/coprime-overlap.md) greater than one, in every base. This excludes one digit opposite a nonconstant triple at any return time. |
| Which periods can occur opposite one another in a single output? | ★ In every base $b\ge3$, two nonconstant strips can extend to arbitrary depth [exactly when their least periods share a factor](docs/strip-periods.md). The [proof](docs/strip-obstruction.md) leads to [exact limits for every coprime pair](docs/strip-limits.md). Periods 3 and 5 reach **20 pairs in base three** and **28 in every larger base**. [Parity](docs/strip-parity.md) and [period two](docs/strip-two.md) explain the exceptions. There are [exactly 14 patterns](docs/strip-shapes.md) at 28 pairs in decimal. |
| When are coprime periods possible at arbitrary depth? | ★ [Exactly in binary](docs/binary-strips.md), with periods 2 and $6k+3$ in either order. Two short blocks give every case. The [proof modulo three](docs/binary-phases.md) excludes all other coprime pairs above one. [Two full joint periods](docs/binary-ceiling.md) already force one period to be 2. With the other odd period $v$ coprime to 3, [exactly](docs/binary-marks.md) $4v$ pairs are possible. |
| How many binary patterns have one alternating side? | ★ The [exact count at every period](docs/binary-loops.md) gives **108** patterns for least periods 2 and 9. The [sharp repetition threshold](docs/binary-finite.md) is 22 pairs for period 9. For periods 2 and 11, [four patterns](docs/binary-patterns.md) attain the finite maximum of 44 pairs. |
| If one output alternates, how many patterns reach the limit? | ★ In base three, [six explicit rows](docs/ternary-strips.md) give either 2 or 6 patterns. In bases from four up, [the count can grow exponentially](docs/strip-alternating.md). At periods 2 and 9, decimal has 462 patterns. [Four carry states](docs/strip-states.md) explain the count. |
| What if we only ask about the next 176 additions? | With 1,000 decimal input digits, an exact deterministic [one-pass test](docs/guarded-comparison.md) needs at least **1,326 bits** at the midpoint. |
| How many zeros keep both copies synchronized in decimal? | Place an arbitrary word between two identical copies of any positive integer. With $\lfloor(3t+10)/5\rfloor$ zeros on either side of the word, both copies follow the reference through step $t$. The [slope and constant are optimal](docs/copy-budget.md). For 196, [5,376,822 zeros per side](docs/decimal-copy.md) suffice through ten million steps. |
| How long does a typical input wait? | In decimal the [new bound](docs/decimal-samples.md) raises the coefficient of $\log_{10}D$ from [eleven sixths](docs/decimal-typical.md) to **four**. There is a [general bound](docs/typical-delay.md) for every base. |
| Can a finite automaton recognize Lychrel numbers? | **No** in every power-of-two base and in bases 3, 5, 6, 9, 11 and 13. Under either convention the [full language is nonregular](docs/lychrel-intersection.md). Encode two sets at opposite ends of the input. It avoids palindromes forever exactly when the sets intersect. |
| How many disjoint paths can start at one width? | In base 802 at least **137,438,953,470** start at 1,000 digits. [Return codes](docs/return-codes.md) give exact meeting criteria and counts within four families. |
| Can a number have many predecessors that have none of their own? | In every power-of-two base $b\ge4$, from 23 digits onward, [an exact count](docs/power-roots.md) grows by a factor of $b$ every two digits. A 23-digit base-four target has exactly 48 ancestors. Every one is a strict Lychrel number. |
| Do exponentially many different targets have only roots as ancestors? | [Yes in 210 bases](docs/alternating-roots.md). At 1,000 digits in base 26, at least $9.15\times10^{804}$ strict roots give at least $5.73\times10^{264}$ different first images. [Lean](formal/Alternating26.lean) gives an exact count for one target per input width from 56. |
| How many numbers can reverse-and-add produce? | [Exact formulas for all bases](docs/two-widths.md) give 1,759,313 ten-digit decimal outputs. Just 21 have parents of two widths. In each power-of-two base above 2, [strict Lychrel targets with both widths](docs/radix-shift.md) exist from seven digits onwards, with a unique one at seven. [In binary](docs/binary-overlap.md) the exact widths are 10 and all widths from 12. |
| How many binary parents can share one target? | [Sharp bounds for two widths](docs/binary-peak.md) are attained by strict Lychrel targets at every width from 17 bits. At 1,000 bits one target has $2^{494}$ long and $2^{495}$ short parents. Both the product and the smaller count are maximal. |
| Which starts reach the same number? | We classified every predecessor of [one seven-digit target](docs/entrance-times.md) in every base. In decimal, **921** starts reach **1,098,900**, counting the target itself. Counting from step 1, their first palindromes occur at steps 10 through 13. |
| Can the same pattern recur at any larger width? | In any base, [a construction using two copies](docs/verified/appendix-lift/README.md) reproduces any finite sequence of palindrome hits and misses at every sufficiently large width. For the first 53 steps from `10000`, **every decimal width from 31 onward** works. |
| Does digit order change the matrix rank? | For the [twelfth-visit test](docs/verified/appendix-paired/README.md) counting from step 1, the usual middle cut at 256 digits has rank **120,828**. Reading opposite digits together keeps every cut at rank **28 or less** at every width. This is one application of arithmetic tensor geometry (ATG). |
| How fast must the numbers grow? | In bases 25 and 26, the [long-run lower limit](docs/dyadic-growth.md) on average growth is at least **2 digits per 9 additions** for every positive start. In binary, if the pattern of length increases eventually repeats with least period at most 18, it [must alternate](docs/binary-periodic-overflow-schedules.md). |
| How many digits can two outer pairs predict? | The [two-pair theorem](docs/dyadic-rates.md) gives a lower bound on length growth for every positive start. In bases 96 through 127, **28 bases** gain at least one digit per six additions on average. Two more gain at least two per 13 additions. The [four exceptions](docs/dyadic-cycles.md) have explicit cycles in the local model. |
| When does one more pair matter? | In bases [three below a power of two](docs/four-pairs.md), starting at 61, the fourth pair gives a strictly better lower bound than the first three. For example every orbit in base 61 gains at least **six digits per 35 steps** in the long run. [Five tight gaps](docs/five-gaps.md) can occur consecutively in the model. A sixth is impossible. |
| How long can increases stay maximally delayed? | Among bases $b=2^L-1$, only base 7 permits arbitrarily long finite streaks. The [exact maxima](docs/mersenne-caps.md) are 5, 15 and 9 increases in bases 3, 15 and 31, then 8 for **every** $L\ge6$. Starting just after an increase lowers each finite maximum by one. |
| Can the same ends hide a palindrome? | For $b=2^L-1$ with $L\ge5$, [change one central digit](docs/scale-digits.md) in any width $D\ge71$. The first and last $\lfloor(D-17)/2\rfloor$ digits agree throughout $8L+1$ steps. Only one orbit hits a palindrome, at $2L$. [Fixing 70 digits](docs/isolated-centers.md) forces the eight tight gaps for every center. |
| How common is a successful construction? | Fix the period. Suppose both ends return to their original digits while a single run of identical digits grows by one. The [fraction of bases admitting this pattern](docs/one-overflow-density.md) tends to **zero** as the base cutoff grows. Other constructions remain possible. |
| Can repeating a carry cycle produce new bases? | The [15-digit catalogue](docs/complete-carry-pumping-catalogue.md) classifies **245,322 templates** for every repetition count. Repeating the same cycle at the same position in any of them never yields a different base. |

The [guide to these results](docs/related-research.md) gives worked examples,
proofs and the limits of each claim. It also explains why [periods below
52 in decimal and 56 in base six](docs/verified/appendix-frontier/README.md)
are ruled out for a single growing constant run with fixed ends, and what
can be proved for auxiliary carry maps.

## Check the results

From the repository root with Python 3.11 or later, verify the ternary family,
print the selected seed and check all 231 original witnesses and the
additional batches.

```sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
python3 -B -I scripts/return_seeds.py
python3 -B -I scripts/single_census.py
python3 -B -I scripts/return_nine.py
python3 -B -I scripts/quinary.py
python3 -B -I scripts/quinary_short.py
python3 -B -I scripts/quinary_earlier.py
python3 -B -I scripts/quinary_span.py
python3 -B -I scripts/quinary_basin.py --small --audit
python3 -B -I scripts/quinary_fibers.py
python3 -B -I scripts/quinary_entrance.py
python3 -B -I scripts/quinary_palindromes.py
python3 -B -I scripts/quinary_codes.py --count 3000
python3 -B -I scripts/quinary_sets.py
python3 -B -I scripts/paired_seeds.py
```

Build the [C++20 search programs](docs/native-search.md) with
[xmake](xmake.lua), GCC, OpenMP and GMP. Python schedules the experiments
and checks the arithmetic independently. To reproduce the scanner tests, run

~~~sh
xmake -j4
xmake test
python3 -B scripts/replay_ordinary.py --bin-dir build/native --groups scan
~~~

The [verification guide](docs/verified/README.md) covers **562 named results**
checked by Lean and Nanoda, the original 209 seed statements and the
computations outside those proofs. See [results and proofs](docs/results.md)
for the new batches and replay commands.

## Citation and scope

**Tab Ye.** *LychrelF — Find Lychrel Number*. Preliminary research,
December 2026. [Archived proof revision](https://archive.softwareheritage.org/swh:1:rev:acf96f3d8bf769a4419f8a003f1cb968daa6aa1d/) · [Archive record](docs/submission-status.md) · [License](LICENSE)

OpenAI Codex assisted with the mathematics, software, formal proofs,
verification and writing. These results have not been peer reviewed.
