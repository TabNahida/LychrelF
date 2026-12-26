# Least bases for a return with any number of growing blocks

**English** · [简体中文](word-returns.zh-CN.md) · [Topic index](topics.md)

## 1. Results

**★ Tab Ye · LychrelF.** Let $T_b$ add a positive integer to its digit
reversal in base $b$. A return can add several blocks at once. They may
have different widths and may contain different digits. Fix finite
digit words $X_i$, nonempty words $U_i$, and positive integers $m,h$.
Ask for a canonical numeral satisfying, for all sufficiently large $k$,

```math
W(k)=X_0 U_1^k X_1 \cdots U_m^k X_m,\qquad T_b^p W(k)=W(k+h).
```

The **least possible bases** for the first eight return lengths are
as follows. The exclusions put no limit on the number of blocks or
on any fixed width. They allow palindromes. Each minimum has a
witness avoiding palindromes forever, including the initial term.

| Additions | Least base | Construction |
|---:|---:|---|
| 1, 2 | impossible | |
| 3 | **3921** | [One growing digit](one-run-period-three.md) |
| 4 | **2** | [Binary 22](reference-proofs.md) |
| 5 | **1634662** | [One growing digit](short-period-minima.md) |
| 6 | **4** | [Quaternary family](short-period-minima.md) |
| 7 | **295** | [Two disjoint families](paired-short.md) |
| 8 | **2** | Two rounds of the binary example |

The return length need not be primitive. The
[complete censuses](../results/word_returns.json) give three further results.

* **Four additions.** Exactly **165** bases through 100,001. There are
  160 [paired cases](paired-short.md) and five more with just one new
  digit, namely 11176, 41576, 49201, 73999 and 94951.
* **Five additions.** Only **1634662 and 1965246** through 2,000,000.
* **Seven additions.** Only **295** through 100,001. For comparison,
  if only a [single constant run](period-seven.md) can grow, the
  minimum is 5,348,360,272.

These are restrictions on a particular form of a proof of infinite
avoidance. A trajectory need never have such a return.

## 2. How the number of blocks is controlled

Restricting the parameter to a progression of step $h$ lets us take
$h=1$, replacing each block by $h$ copies. Thus the length increment
$g$ is the sum of the new block widths. The initial and final words
agree at every fixed distance from either end for large $k$.
The [endpoint bounds](universal-exterior-growth.md) give

```math
p\le (1+\lfloor\log_2 b\rfloor)g,\qquad
3g\le2p\quad (b=3,4),\qquad
2g\le p\quad (b\ge5).
```

* If $g=1$, only a [single run](one-run-period-three.md) is possible.
* If $g=2$, two blocks are already a paired return. A single block
  of width two must be constant by the [period-two theorem](periodic-bulk-dynamics.md).
  Split it into two one-digit blocks.
* For $g=3$ the next section handles the additional cases. Growth
  four needs only a few small-base exterior tests for the minima.
  For eight steps the binary witness alone suffices.

The use of the period-two theorem requires only a recurring **outer**
strip. For any fixed number of additions, the carry maps across a
repeating word settle within one copy. Each is constant or the identity
on a bit. Take arbitrarily large parameters with the same overflow
schedule and the same entering carries in the settled strip. Its
two outer periods still divide two, even when the words have different
lengths. Returning restores the initial outer strip. This argument
does not require the same schedule for successive rounds.

**Binary.** The last bit changes every step, excluding odd periods.
For two and six steps, the [exterior equations](paired-periods.md)
leave just 11 cyclic schedules to test altogether, since $2g\ge p$.
After removing self-loops every reachable graph is acyclic. Only
`01` and `010101` have a loop, in each case unique with complementary
constant outer digits. Thus $g=1$ or $g=3$. With one growing block its
digits would have to be constant on the whole block. With several
blocks of total width three both outer blocks are constant and the
only possible additional block has width one. In either case the
middle lies deep in a constant run. Each addition preserves a constant
middle up to a bounded loss at either end of this run. Starting far
enough along the returning family therefore gives a permanently
flat center. The [center theorem](centre-split.md) rules this out in binary.

## 3. Why three new digits are different

Use the [exterior graph](paired-periods.md) with the prescribed number
of overflows. A return would give arbitrarily long paths from its
root. For all but a few schedules the graph ends immediately or is
a finite tree. The remaining cases in the [computation](../results/word_returns.json)
all have $g=3$, $p=5$ or $7$, and $M^2\nmid n$, where

```math
n=b-1,\qquad M=2^p-1\in\{31,127\}.
```

Let $D$ be the sum of the three inserted digits and $E$ the digit
sum of the fixed pieces. Reversal preserves value modulo $n$. Subtract
the return congruences at two consecutive parameters to obtain

```math
M D\equiv0\pmod n,\qquad M E\equiv D\pmod n.
```

Since $M$ is prime and its square does not divide $n$, these imply
$n\mid D$. Indeed, if $M\mid n$, then $n/M$ and $M$ are coprime
divisors of $D$.

**More than one block.** The two outer words have period at most two,
so both are constant by the same period-two theorem. If they have
equal digits, the [single-run reduction](paired-short.md) replaces
the middle by a single run, preserving the exterior and growth.
To see why this exhausts that case, once the equal digits become
unequal they must be opposite extremes. Subsequent steps then give
opposite extremes or identical extremes. They cannot return to the
original equal nonextreme digits. The one-run results exclude growth
three here. In ternary, the only nonextreme digit is 1, which cannot
return after doubling modulo two.

Otherwise their sum must be $n$. A different sum forces the next
digits to be equal. The only way to become unequal again gives
opposite extremes. The third inserted digit is now either 0 or $n$.
It is the digit in the long central run, even when one of the two
outer blocks has width two. The center remains flat for any fixed
number of additions as its width tends to infinity. A return would
therefore keep it flat forever. This contradicts the
[center bound with zero initial delay](centre-split.md).

**One block.** Only a genuinely three-periodic interior remains.
A constant block is covered by the single-run result. The cases
$D=0,3n$ are constant. The remaining sums are $n$ and $2n$.

## 4. The reflection axis of a triple

Index positions from the right modulo three. Reflection sends
$i$ to $L-1-i$ in a numeral of length $L$. Exactly one residue
$j$ is fixed. Write $u$ for the digit there. The pair sums are
$2u$ on that residue and $D-u$ on the other two. At least one
sum differs from $n$, so cyclic carries are unique. When a new
leading digit is created, the axis moves to $j+2$ modulo three.

Complement a triple with sum $2n$ to normalize its sum to
$n$. Track the parity of these complements. The two off-axis
columns have sum $n-u$ and produce zero carry, including at $u=0$
since the axis then clears the carry. Only the axis can send a
one. The following table gives the **normalized** next digit.

```math
\begin{array}{c|cc|c}
 & \delta=0 & \delta=1 & \text{flip}\\ \hline
 2u<b    & n-2u & u   & 1\\
 2u\ge b & 2u-b & n-u & 0
\end{array}
```

Here $\delta$ records growth. Without growth the new axis digit
before normalization is the sum at the old axis reduced modulo $b$.
With growth it is the off-axis digit immediately **before** the old
axis in carry order. Its incoming carry is zero. The next triple
sums to $2n$ when the axis sends zero, and $n$ otherwise. This
proves the table, since complementing every digit also complements
each unique cyclic carry.

For the only seven-step schedule requiring this test, `0010101`,
the first, fourth and sixth inputs are small because each follows
a growth. An even number of flips is required. The eight remaining
branches give the following necessary conditions, in no particular
order.

```math
17u\in\{5n,6n,7n,8n,\ n-4,2n-4,3n-4,4n-4\}.
```

In particular $n$ must be congruent to 0, 1, 2, 4 or 7 modulo 17.
For example, the branch with its only large input on the seventh
step gives $u\mapsto 6n-16u$, hence $17u=6n$.

## 5. Finite checks

The [C++ search](../scripts/word_returns.cpp) compares the sets of
successors from two [column solvers](../scripts/return_cuts.hpp) at
each vertex of the tree test. A repeated vertex or more than 5,000
vertices triggers a different test. It never counts as a rejection.

At a depth divisible by three the low carry comes from residue
two. The outgoing high carry comes from residue $2j$.
On a growing step store the preceding high sum, at residue $2j+1$,
minus $b$ times its outgoing high carry. These data give the
[exterior cut](paired-periods.md) exactly. One calculation tries
every axis digit, computes the three actual sums and passes a bit
around them twice. The other solves the affine branches above and
constructs the cuts directly. Both include three alignments and
both complement choices. They must produce identical sets.

The seven-step search passes **654** bases to this second test
and obtains **1,968** target cuts in total. Two independent
inward and outward transition calculations test reachability.
Each stops only after exhausting one side with no intersection.
The two searches expand 2,938,232 and 2,568,021 cuts respectively.
Neither finds a meeting. The [Python driver](../scripts/word_returns.py)
also checks every short binary graph and combines the results with
the [paired census](../results/paired_short.json), the
[period-four](../results/period_four_census.json) and
[period-five](../results/short_periods.json) single runs and the
[seven-step one-run bound](period-seven.md).

These exclusions are mathematical arguments with finite computations.
The [formal checks for the two base-295 examples](paired-short.md)
concern their avoidance and disjointness.

```sh
xmake -j 2 word_returns
python3 -I -B scripts/word_returns.py --bin-dir build/native
```
