# Two digit orders for the decimal shift tensor

**English** · [简体中文](tenfold-rank.zh-CN.md) · [Topic index](topics.md)

Let the indicator tensor of order $D$ be 1 on decimal words with a nonzero leading digit that [ever reach ten times their starting value](decimal-tenfold.md), and 0 elsewhere. A cut turns the tensor into a matrix, with prefixes indexing rows and remaining symbols indexing columns. All exact ranks below hold over **every field**.

| Reading order | Largest cut rank at 200 digits |
|---|---:|
| Most significant to least significant | 218,922,995,835,248,557,876 |
| Outside pairs first, then the center if present | 18 |

A pair is **one symbol** of an alphabet of size 100. We cut only between whole pairs, or just before the final center. This distinction matters if the tensor is stored as a tensor train.

## The ordinary order

Set $m=\lfloor D/2\rfloor$. Use the budget count $B_a$ from the classification. Each accepted word is uniquely specified by **either** its first $m$ digits **or** its last $m$ digits, including which delay it uses. The two leading blocks begin with `10` and `11`. The trailing digits are 9 and 4. Once the delay is known, strip the fixed block and read each run until the next block marker. A partial central run uses all remaining space. Reflection restores the missing lengths. [TenfoldRead](../formal/TenfoldRead.lean) and [TenfoldProjection](../formal/TenfoldProjection.lean) prove recovery, including odd lengths, for positive integers.

After deleting zero rows and columns, the middle matrix is a permutation matrix. Its rank equals the support size, so it is maximal among all cuts.

```math
N_D=B_2(m-2)+B_7(m-7).
```

Over the reals or complex numbers, even approximation has an exact cost. For $N_D>0$ the least relative Frobenius error with tensor-train ranks at most $r$ is

```math
\sqrt{\max(0,1-r/N_D)} .
```

The middle matrix has $N_D$ singular values equal to one. The best rank bound for this matrix gives the lower bound. Keeping any $\min(r,N_D)$ accepted words as individual coordinate tensors attains it at every cut simultaneously.

For a cut after $i$ digits put $s=\min(i,D-i)$. Within one delay, the answer is the number of distinct prefixes on the shorter side since the other side identifies the full word. It is zero if $m<a$ and one if $s\le a\le m$. Otherwise set $j=s-a$. The exact rank contribution is

```math
B_a(j)+\sum_{\substack{1\le h<a,\ h\le j\\a-h\le m-s}} B_a(j-h).
```

The first term counts prefixes ending on a block boundary or inside the following run. The remaining terms stop $h$ digits into a new block that still fits before the middle. The first digit of a new block differs from the loop digit, in either reading direction. Add the two contributions except at $i=0,1,D$, where the combined rank is one if the support is nonempty.

## Outside pairs

For fixed blocks $H,L$ of length $a$, form $P$ by pairing $H$ with reversed $L$, and $Q$ by pairing $L$ with reversed $H$. The following is a complete description of accepted pairs.

1. Read $P$ once. After $P$ either repeat $(9,9)$ or start $Q$.
2. After $Q$ either repeat $(0,0)$ or start $P$.
3. Stop only at a block boundary or after a repeat. A final single digit must be the current repeat digit.

The 18 fixed pair labels in both cycles together are all distinct, and none equals a repeat pair. After $i\ge a$ pairs the possible positions in the cycle $QP$ are

```math
0\le v\le\min(2a-1,i-a),\qquad (-v\bmod a)\le m-i.
```

The residue means the number of pairs still needed to finish the current block. Every listed position is reachable by waiting after the opening block, then taking $v$ nonrepeat steps. At an earlier cut within that opening block there is at most one row per delay. This gives the bound $4+14=18$.

For the exact rank, count distinct nonempty residual rows. If another fixed block can be started and finished, or a current block must be completed, that row has a private continuation beginning with its own fixed pair. Rows that can only repeat are singletons. Identify equal singletons across the delays, including the empty continuation at an even end. This leaves a triangular minor with diagonal entries one. [The cut evaluator](../scripts/tenfold.py) implements the rule and checks small supports by eliminating private coordinates directly.

All 14 positions of the longer cycle require $i\ge20$ and $m-i\ge6$. At $i=20$ these suffice for both cycles. Even with exactly six remaining pairs, the two boundary rows of the longer cycle are different singletons, and every other row has a private continuation. Thus the maximum is 18 **exactly from 52 digits on**.
