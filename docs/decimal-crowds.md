# A stronger exponent for one-step mergers into any decimal orbit

**English** · [简体中文](decimal-crowds.zh-CN.md) · [Topic index](topics.md)

Pick **any** positive integer in base ten. At some later point, many integers of the same width will all reach the same point on its orbit in one step. Each is a nonpalindrome with no positive predecessor, which we call a root. The exponent in the [earlier estimate](decimal-roots.md) can be raised from $1/2$ to $11/21$. The gain comes from counting how long each run of zeros or nines can last and what had to happen before it formed.

**Update.** The [three-fifths bound](decimal-surge.md) gains more by tracking the movement of both ends of a run per digit of width gained. Its numerical comparison includes this estimate.

## 1. A statement with only integer parameters

Write $T$ for one addition of the reversed digits, $w$ for decimal width and $x_t=T^t(x)$, continuing after any palindrome. Choose positive integers $s,N$ and an integer $k\ge0$. The [formal theorem](../formal/DecimalCrowds.lean) gives two versions.

**Simple form.** If $w(x)\ge30s^{21}+2$ and $k+3\le s^{11}$, then for some $0\le t\le150s^{21}+1$ at least $2^k$ distinct roots $y$ satisfy

```math
w(y)=w(x_t),\qquad T(y)=x_{t+1}.
```

**Finer test.** Set $K=k+3$. Assume $w(x)\ge2N+2$ and $K<N$. The same conclusion holds with $0\le t\le10N+1$ whenever

```math
(11K-1)^{10}(12K)^{11}<10^{10}(N-K)^{11}.
```

On any orbit, consider the first term of a sufficiently large width $D$. Taking $s$ maximal in the simple form gives at least $2^{cD^{11/21}}$ roots within the next $5D$ additions for some absolute $c>0$. The orbit visits every larger width because its integers increase strictly and each addition gains at most one digit.

If a decimal Lychrel number exists under the convention that testing starts after one addition, every root obtained on its orbit passes even the stricter test starting at time zero. They merge immediately, so the count gives no lower bound of the same size on disjoint orbits. The existence question remains open.

## 2. When does the larger exponent help?

The [integer comparisons](../results/decimal_crowds.json) below use the same starting width $2N+2$ and horizon $10N+2$. Entries give $k$ in the guarantee of $2^k$ roots. For the earlier bound take $(k+3)^2+1\le2N$ and start the width window at the given term. Every five additions gain at least one digit, and the final adjustment takes at most two steps.

| $N$ | Earlier estimate | Finer test |
|---:|---:|---:|
| $10^6$ | 1,411 | 358 |
| $10^{20}$ | 14,142,135,620 | 7,783,846,429 |
| $10^{30}$ | 1,414,213,562,373,092 | 1,346,757,792,898,479 |
| $10^{40}$ | 141,421,356,237,309,504,877 | 233,015,459,453,045,709,464 |

The earlier estimate remains stronger at ordinary computational scales. These rows evaluate the inequalities only. They do not require constructing a number with $10^{40}$ digits.

## 3. Count a rectangle of sums

Arrange $10N$ successive terms in rows, starting at $x$. In each row take the first $N$ sums of opposite digits, from the outside in. Call a sum active if it is between 1 and 17. Sum 0 forces two zeros and sum 18 forces two nines. Group consecutive copies of the **same** extreme sum into runs.

At each cell let $d$ be the length of the run ending there, with $d=0$ at active cells. For $l\ge0$ count three sets of cells.

* $H_l$ counts cells with $d\le l$. In particular $H_0$ counts active cells.
* $B_l$ counts cells with $d=l+1$. Thus $H_{l+1}=H_l+B_l$.
* $U_l$ counts cells that belong to no run of length $l+1$ or more, even if that run extends past the rectangle on the right.

Each cell counted in $B_l$ has $l$ predecessors in its own run. These sets are disjoint in each row. All those predecessors belong to $H_l$ and none belongs to $U_l$. The [row count](../formal/CrowdRows.lean) gives

```math
U_l+lB_l\le H_l.
```

## 4. How far back can the same run go?

Fix a column $i$ with $d\ge l+1$. [Pull back the whole block](../formal/CrowdBlocks.lean) ending there. The two adjacent-column rules in the [first proof](decimal-roots.md) apply. If the width gain is $e\in\lbrace 0,1\rbrace$, the previous row either has a constant extreme block of length at least $l+1+e$ at the same right endpoint, or all $l+1$ positions were active. In the second case call this the birth of the block.

Between births at this column the exact value $d=l+1$ can occur at most five times. It cannot persist across a width gain. Without a gain the positive outer sum at least doubles, and five doublings would exceed 18. See [the time bound](../formal/CrowdAges.lean).

Let $r=\lfloor l/2\rfloor+1$. In the $r$ rows just before a birth, the cell at $i-\lfloor l/2\rfloor$ belongs to $U_l$. Indeed, a constant extreme block can lose at most one cell at each end per addition. Every interior column with both neighbors in the same block still produces two zeros or two nines. If such a block of length $l+1$ covered that central cell $h<r$ steps before the all-active row, the surviving interval would meet the all-active strip, a contradiction.

At fixed $i$ these charged rows contain no block of the required length ending at $i$. Count back from the last occurrence, skip its preceding charged rows, and repeat. At most the first stretch is free. Different right endpoints charge different columns. Summing the [column counts](../formal/CrowdColumns.lean) gives

```math
rB_l\le5rN+5U_l.
```

## 5. Where the exponent comes from

Using $l\le2r$ and the row bound gives $11lB_l\le10H_l+5lN$. Write $G_l=\max(0,H_l-5lN)$. The case $l=0$ gives $G_1\le6H_0$ by the column count. For $l\ge1$ we obtain

```math
11lG_{l+1}\le(11l+10)G_l,
\qquad
10^{10}G_l^{11}\le(11l-1)^{10}(6H_0)^{11}.
```

For the second inequality, put $u=11l-1$. The elementary bound $(u+11)u^{10}\le(u+1)^{11}$ makes $G_l^{11}/(11l-1)^{10}$ nonincreasing. The [integer proof](../formal/CrowdBudget.lean) uses no real arithmetic.

Suppose every row has at most $K$ active positions. No block of length $K+1$ can be born. By step $5N$ all such blocks in the rectangle have disappeared, since $N$ gains would pull them back beyond the outer edge. The [last half of the rectangle](../formal/CrowdHarvest.lean) gives $H_K\ge5N^2$, whereas $H_0\le10NK$. Substitution yields

```math
10^{10}(N-K)^{11}\le(11K-1)^{10}(12K)^{11}.
```

This contradicts the finer test. A row therefore has at least $K+1=k+4$ active positions. Drop the first two positions and use the [two-step adjustment](../formal/DecimalSupply.lean) and [root construction](../formal/DecimalSplits.lean) to obtain $2^k$ roots. The simple form follows by putting $N=15s^{21}$ and $K\le s^{11}$, using $11^{10}\cdot12^{11}<10^{10}\cdot14^{11}$.

## 6. Verification

The [replay report](../results/decimal_crowds_lean.json) includes the theorem statements, source fingerprints and 3,652 declarations checked by Lean and Nanoda. Both rejected an altered proof. [Python](../scripts/decimal_crowds.py) independently checks five finite rectangles using decimal integers and evaluates the power test with no floating-point conversion.

```sh
xmake -b decimal_roots
python3 -B -m unittest tests.test_decimal_crowds tests.test_decimal_roots
python3 -I -B scripts/decimal_crowds.py --lean
```
