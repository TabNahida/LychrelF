# One equality that proves an orbit avoids palindromes

**English** · [简体中文](slow-returns.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In binary take any $D$-bit number $x$ with $D\ge4$. Perform four ordinary reverse-and-add steps. If the answer is $2x+3\cdot2^{D-1}$, the orbit never visits a palindrome. For instance $84$ passes since its first four outputs are $105,180,225,360$. Distinct passing inputs with the same width have trajectories that never meet.

**Binary converse.** [Bounded excess over half growth](binary-rate.md) is equivalent to eventually passing the four-step test. For an input satisfying the displayed test below, [every positive index reduces to one](half-cycles.md) in binary.

## 1. A test in every power-of-two base

Take $b=2^r$, $r\ge1$. Put $R=r+1$, $n=b-1$ and write $T$ for adding the base-$b$ digit reversal, dropping leading zeros in the reversal. For any $D$-digit input with $D\ge4$ and any positive integer $h$, set $P=b^h$. Check only

```math
T^{2hR}(x) = P x + (b+1)b^{D-2}P(P-1).
```

**Theorem.** If this holds, the input and all its iterates are nonpalindromic. The equality forces the two outer pairs of digits. There is a possibly zero-padded word $C$ of length $D-4$ such that, for all $j\ge0$,

```math
x = (10\, C\,00)_b,\qquad
T^{2jhR}(x)=(10\, n^{jh} C\,0^{jh}00)_b .
```

Here powers inside digit strings mean repetition. Every $R$ additions increase width by exactly one. Each sample $x_j=T^{jR}(x)$ satisfies the same test with the same $h$ and its new width $D+j$. This is a sufficient test. The [counting graph](slow-graph.md) gives every solution for $h=1$.

The [least passing index](slow-periods.md) divides every other one and is unchanged across complete rounds. For [indices one through seven](slow-rings.md), testing index one always suffices.

## 2. Why the equality fixes the outer digits

The target lies in $[b^{D+2h-1},b^{D+2h})$. To see this, divide it by $P^2$. The result is a weighted average of $x$ and $(b+1)b^{D-2}$, both within the starting width. The target ends in zero. Whenever a positive output ends in zero, the outer input digits must sum to $b$, so this last step added a digit.

While the width stays fixed, the outer sum at least doubles with each step. It starts at one or more and a sum of at least $b$ guarantees an overflow on the next step. Every $R$ consecutive additions therefore gain at least one digit. Applying the bound to the prefix through $x_{2h-1}$ shows that the final $R$ steps consist of $r$ ordinary steps followed by one overflow. To end those $r$ steps at exactly $b$, the outer sum must start at one and double exactly. Thus $x_{2h-1}$ starts with one and ends with zero. Repeat backwards to $x$ itself.

Now $b\mid x$, so the target ends in two zeros, even for $h=1$. In the last overflow the second pair just before addition has sum $b-1$, since the incoming low carry is one and the next low output digit is zero. During the preceding $r$ steps no carry from this pair reached the high outer digit, because doubling was exact. None came from the low outer digit either. At ordinary step $i$ the second sum changes from $q_i$ to $2q_i+c_i$ with a single incoming bit from the interior. Hence

```math
b-1=bq_0+\sum_{i=0}^{r-1}2^{r-1-i}c_i .
```

The low side cannot have carried out during these steps since the high side did not. Thus $q_0=0$ and every $c_i=1$. This propagates the two trailing zeros backwards from sample to sample. In each interval the first two digits, and the last two in reading order, are as follows.

| Steps since sample | First two | Last two | Unequal pair |
|---|---|---|---|
| 0 | $1,0$ | $0,0$ | First |
| $1\le i\le r$, $d=2^{i-1}$ | $d,d$ | $d-1,d$ | Second |

## 3. From one return to all later ones

Write $P_k$ for inserting $k$ copies of $n$ after the first two digits and $k$ zeros before the last two at a sample. At an intermediate step insert zeros on the left and copies of $n$ on the right instead. This preserves every addition with its actual carries. In fact each new pair has sum $n$. During an ordinary step the high side takes a carry of one and emits digit zero, while the low side has no carry and emits $n$. At the overflow, the low side now carries one along the inserted run. The extra leading digit shifts the high side one place. The [two boundary identities](../formal/SlowEdge.lean) check the shift including the interfaces to the unaltered middle.

The numerical target is exactly $P_h(x)$ by positional notation. Adding the extra pairs to the original finite segment gives $T^{2hR}(P_k(x))=P_{k+h}(x)$ for every $k\ge0$, with an unequal outer pair throughout. Concatenation proves strict avoidance. The insertion also commutes with any whole number of intervals on this orbit, so $T^{2hR}(x_j)=P_h(x_j)$.

## 4. Exact intersection test

Let $x,y$ pass the test in the same base, possibly with different choices of $h$. Suppose $y$ is $j$ digits longer, $j\ge0$. Then for all $s,t\ge0$,

```math
T^t(x)=T^s(y)\quad\Longleftrightarrow\quad
t=s+jR\ \text{ and }\ y=T^{jR}(x).
```

First take equal starting widths. If the times differ, advance the earlier time to a later sample. The other trajectory at that same sample index has already attained the common width. Its purported later hit ends in zero, requiring a further overflow, a contradiction. For equal times advance both to a common multiple of the two return lengths. The inserted words can be cancelled, so the inputs coincide. For unequal widths start instead at $x_j$.

[Lean certificate](../formal/SlowCertificate.lean) · [Sample invariance](../formal/SlowStay.lean) · [Intersection](../formal/SlowMeeting.lean) · [Lean and Nanoda replay](../results/slow_returns_lean.json)

```sh
python3 -B -I scripts/slow_returns.py --lean
```
