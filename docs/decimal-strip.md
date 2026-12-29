# Nine observations determine a decimal orbit from step two

**English** · [简体中文](decimal-strip.zh-CN.md) · [Topic index](topics.md)

Let $T$ add a number to its decimal reversal. When doing the addition by hand, keep the growth bit and two boundary values after every **second** pair of columns. Two positive integers of the same width with the same records for nine successive additions must agree from the second addition onward. **Six additions suffice if the first gains a digit.** Both limits are sharp.

This is an exact reconstruction theorem for records taken all the way to the middle. A short outer prefix alone cannot determine the orbit. The theorem applies through palindromes and does not decide whether 196 is Lychrel.

## 1. What is recorded

Number positions from zero at each end. For the input let $q_i$ be the sum of the two digits at depth $i$. At the output let $h_i,l_i$ be the digits from the high and low ends respectively. Put $d=10$ on growth and $d=1$ otherwise. Begin with $(a_0,c_0)=(0,0)$. The [cut equations](../formal/StripDigits.lean) are

```math
\begin{aligned}
q_i+10a_i &= d h_i+a_{i+1}, & -1\le a_i &<d,\\
q_i+c_i &= l_i+10c_{i+1}, & 0\le c_i &\le1.
\end{aligned}
```

Here $c_i$ is the carry from the low end. To obtain $a_i$, add the first $i$ digits of the input and its reversal as two padded blocks, then subtract $d$ times the first $i$ output digits. Reversal in the actual addition never pads the result. Lean stores $a_i+1$ to work with natural numbers.

Fix the initial width $w\ge2$ and choose $2m\le w\le4m$. At every step retain $d$ and the cuts $(a_i,c_i)$ at $i=0,2,\ldots,2m$. Keep $m$ unchanged even as the number grows. The shortest such grid uses $m=\lceil w/4\rceil$.

## 2. How two adjacent columns become determined

First read just two cuts at depths $j,j+2$. The two inputs may even have different widths and use different depths, provided both columns exist. Compare two histories with the same outer cuts of this interval at each time. Call the two input sums $u,v$ and their successors $u',v'$. The symbol $\Delta$ subtracts the second history from the first. Eliminating the digits gives

```math
d\Delta(u'-v')\equiv(d+1)\Delta(u-v)\pmod{11}.
```

A growth step resets this difference to zero modulo eleven. A step of constant width preserves that congruence. On the **next growth**, the right cut fixes $v$ modulo ten. Its low carry puts $v$ in either $[0,9]$ or $[9,18]$, so $v$ is unique. The first sums can then differ only by eleven or zero.

The [local calculation](../formal/StripStep.lean) rules out eleven. If $v=9$, its low carry is transmitted unchanged, restricting both first sums to an interval of length nine. Otherwise look one step back. On growth the first high digits can differ by at most one, so the corresponding sums differ by at most ten. On a constant-width step, equal second outputs other than nine force equal middle cuts. This follows by subtracting the two equations for the second column. The first output sums then differ by an even number.

Now work backwards. A constant-width step is injective for the two sums at fixed cuts. On growth, two different inputs producing identical output sums must agree in the second column, with that common sum different from nine, and differ by nine in the first. A preceding growth excludes this by the congruence. A preceding constant-width step excludes it by parity. Thus the [only possible merger](../formal/StripMerge.lean) is at time zero. From time one the sums are determined, as is the intervening cut for each subsequent observed addition.

In a closed period containing any growth there is no initial exception. For any two fixed bounding cuts over the period there is **at most one intermediate cut history**. This [cyclic form](../formal/StripChain.lean) applies to the abstract column equations, without assuming a whole integer realizes the period.

## 3. From local sums to an orbit

A leading sum at least doubles on a constant-width step and is at most eighteen. Any five additions therefore include growth. Any nine include **two** gains. In the only tight case the first four are flat, so the leading sum is already at least sixteen. At the next growth it becomes at least seven, forcing a second gain soon after. This [timing argument](../formal/StripDigits.lean) gives the nine-step and six-step horizons.

Apply the local result at every even cut. Reflection gives the first image's full sequence of opposite sums. If $w=4m$ and the first step grows, one new central digit is exposed. Its value is $a_{2m}+c_{2m}$ by the [central carry identity](../formal/StripCover.lean). The full sum sequence determines the next integer. Thus $T^2(x)=T^2(y)$, and even the observations coincide for every future length. If the first addition preserves width, already $T(x)=T(y)$.

These [integer examples](../formal/DecimalGrid.lean) give sharp limits. In the last row the first images differ but both second images are 1,111,001,111.

| Starts | Common records | Consequence |
|---|---:|---|
| 99,290,001 and 99,390,001 | 5 | First step grows. Second images differ. |
| 15,030,000 and 15,130,000 | 8 | Second images differ. |
| 901,000,001 and 909,000,101 | All lengths | First images differ. |

## 4. Actual orbit of 196

The [two local limits](../formal/StripOrbit.lean) occur on the trajectory of 196. Let $x=T^t(196)$. The table compares two columns at depth $j$ with a second integer $y$. Here only the bounding cuts of those two columns are compared.

| $t$ | $j$ | $y$ | Shared steps | Sums after one addition |
|---:|---:|---|---:|---|
| 260 | 22 | $x+10^{92}$ | 5 | $(9,10)$ / $(10,11)$ |
| 406 | 83 | $x-10^{97}$ | 8 | $(17,18)$ / $(15,18)$ |

In the [finite survey](../results/decimal_strip.json) over $0\le t<5000$, 85 windows have growth pattern `10000`. Among 49,725 two-column positions wholly outside the middle, 1,545 admit another pair of sums which stays different through the window. There are 2,650 such replacements, 1,372 changing a single sum by one. The pattern `00010000` occurs 21 times. Of 9,593 positions, 56 admit a replacement, each a unit change. The [C++ search](../scripts/decimal_strip.cpp) replays each accepted replacement on actual digits. These counts cover the specified patterns and two-column changes only.

A short local record alone cannot settle the next palindrome. At depth one, 9,167,001 and 9,267,001 give the same five readings but first reach a palindrome at steps 42 and 13. [Counting complete records](decimal-grid.md) instead gives large sets with provably identical tails.

## 5. Verification and motivation

The question of what local observations determine globally was inspired by the comparison questions in OpenAI's [second synthetic arithmetic cohomology preprint](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026). The arguments here are elementary carry equations. They use no cohomology theorem or assumption about the preprint.

[Lean and Nanoda](../results/decimal_strip_lean.json) checked 3,571 declarations, including the two 196 examples. Both rejected a modified proof. [Python](../scripts/decimal_strip.py) uses whole prefixes and suffixes to check the examples independently.

```sh
xmake -b decimal_strip
python3 -I -B scripts/decimal_strip.py --native
python3 -B -m unittest tests.test_decimal_strip
python3 -I -B scripts/decimal_strip.py --lean
```
