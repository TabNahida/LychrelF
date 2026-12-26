# How many base-five starts merge in one addition?

**English** · [简体中文](quinary-fibers.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $u$ be the [1,595-digit seed](../results/quinary_short.txt)
and let $T$ be base-five reverse-and-add. How many positive integers can reach
$y=T(u)$ after **any positive number of additions**? With no restriction on
time or input width, the exact answer is

```math
N=2^{525}\,3^{205}\,5^{153}>6.2\times10^{362}.
```

All of these starts have 1,595 digits. Each is odd, has no predecessor and
avoids palindromes from time zero. Every one reaches $y$ in **one step**.
Including $y$ itself brings the count to $N+1$. These paths share their future.
For paths that never meet, see [disjoint trajectories](quinary-orbits.md).

**Why can we rule out every other time and width?** The leading digit of
$y$ is 2. Both a shorter input and its reversal would be less than $5^{1594}$.
An input with more than 1,595 digits would already exceed $y$.
Moreover, reversing digits preserves the residue modulo $b-1$. In any base,

```math
T_b^t(x)\equiv 2^t x \pmod{b-1}.
```

In base five, $y$ leaves remainder 2 modulo 4. Every first-step input
must therefore be odd. Every second or later output is divisible by 4,
so no earlier generation is possible. The [general congruence](../formal/OrbitResidue.lean)
and [complete ancestor theorem](../formal/QuinaryRoots.lean) combine with
the [fixed-width enumeration](../formal/QuinaryFibers.lean) below.

## 1. Why the output fixes every opposite sum

Take any base $b\ge2$ and fix the input width. For a word with high
digit $a$, low digit $c$ and interior $w$ of width $n$, set $q=a+c$.
Write $S(w)$ for the sum of the values of $w$ and its reversal, keeping
zeros in their positions. The integer result is

```math
S(awc)=q+b\left(qb^n+S(w)\right),\qquad 0\le S(w)<2b^n .
```

Two possible outer sums must agree modulo $b$. Increasing $q$ by at
least $b$ increases the term $qb^n$ by at least $2b^n$. The whole
interior cannot compensate. Hence $q$ is unique, as is the new target
$S(w)$. Repeat until only the central digit or the empty word remains.
When trying to invert an arbitrary output there may be no valid profile.

For the pair at depth $j$ from the outside, the allowed high digits
form an interval. Let $f_0=1$ to prohibit a leading zero and $f_j=0$
for $j>0$. The number of choices is

```math
m_j=\max\left(0,\ \min(b,q_j+1)-\max(f_j,q_j+1-b)\right).
```

The low digit is then forced. Different pairs split independently,
so there are exactly $\prod_j m_j$ inputs. One odd sum is enough to
exclude every starting palindrome. After one addition every input
shares the [certified orbit](quinary.md). This argument, including
a bijection from integer indices to the inputs, is formalized for
arbitrary bases in [ImagePairs.lean](../formal/ImagePairs.lean).

## 2. Reproducing the number

The first opposite sum is 2. Its only allowed splits are $(1,1)$
and $(2,0)$. The center digit is 3. The 797 pairs include 328 odd
sums. Grouping them by their number of splits gives

| $m_j$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Pairs | 110 | 133 | 205 | 196 | 153 |

This short check uses only the starting digits.

```python
from math import prod
from pathlib import Path

u = Path("results/quinary_short.txt").read_text().strip()
assert len(u) == 1595 and u[797] == "3"
q = [int(u[i])+int(u[-1-i]) for i in range(797)]
ways = [min(5, s+1)-max(int(i == 0), s-4) for i, s in enumerate(q)]
assert sum(s % 2 for s in q) == 328
assert [ways.count(i) for i in range(1, 6)] == [110, 133, 205, 196, 153]
assert prod(ways) == 2**525 * 3**205 * 5**153 > 62 * 10**361
```

## 3. A bound at every larger length

Write $u_t=T^t(u)$. For each $D$, let $F_D$ count all $D$-digit
preimages of $u_{t+1}$ over those times $t$ when $u_t$ has $D$ digits.
These sets are disjoint since positive orbits increase strictly.
The [finite table](../results/quinary_fibers.json) checks times 0 through
79. Each profile has an odd sum. After step 58, advancing 22 steps
inserts five extra opposite pairs of sum four. Each contributes
a factor of five. All of the other sums stay the same. Step 58 is
the first at width 1,622. Thus

```math
F_{D+10}=3125F_D\quad(D\ge1622),\qquad
L_5(D)\ge F_D\ge N\,5^{\max(0,\lfloor(D-1621)/2\rfloor)}
\quad(D\ge1595).
```

Here $L_5(D)$ counts **all** strict Lychrel numbers with $D$ digits.
The last inequality follows by checking lengths 1,595 to 1,631
and using the recurrence. The [multi-step bound](paired-preimages.md)
grows faster asymptotically. The explicit bound here already applies
at 1,595 digits. The table and recurrence supplement the Lean count
for the single target $T(u)$.

## 4. Digit order and rank

Consider just the test $T(x)=T(u)$ on 1,595 digits. Give invalid
strings value zero, including strings with a leading zero. For **any**
partition of the input positions into rows and columns, its matrix has
the following rank over every field.

```math
\mathrm{rank} A=\prod_{j\ \mathrm{split}}m_j .
```

A pair entirely on one side gives a nonzero vector of rank one. A
split pair gives a partial permutation matrix of rank $m_j$. The
center contributes a single allowed digit. After permuting rows and
columns the matrix is the Kronecker product of these factors.

The ordinary middle cut therefore has rank $N$, with
$2^{1205}<N<2^{1206}$. A deterministic one-pass test needs at least
1,206 bits there. Reading opposite digits consecutively keeps **every**
rank at most five. This is optimal among all orders because some pair
has five splits and every order separates that pair at some cut.
These ranks concern one fixed target. For the full membership tests see
[set intersection](lychrel-intersection.md).

## 5. Verification

The [checker](../scripts/quinary_fibers.py) recovers every sum from
the output and compares the profile with the input. The second command
prints the first preimage in numeric order. Indices run from zero to
$N-1$. The third command regenerates the [dual-kernel report](../results/quinary_fibers_lean.json).

```sh
python3 -B -I scripts/quinary_fibers.py
python3 -B -I scripts/quinary_fibers.py --index 0
python3 -B -I scripts/quinary_fibers.py --lean
```
