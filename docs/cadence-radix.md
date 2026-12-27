# Recovering a base when the growth steps do not alternate

**English** · [简体中文](cadence-radix.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** An exterior return records what happens at the two ends of a numeral. Suppose every growth is followed by at least one ordinary addition and some growth is followed by at least two. Keep the carry bits and the depths of a repeated cut. **At most one base fits.** The number of growing runs and the digits used in them need not be known. We can even replace the repeated cut by a [short prefix and a bound on the base](cadence-spacing.md).

The [alternating case](rim-radix.md) has its own proof using just four totals. Here the groups can have different lengths and their order matters. For [adjacent growths](cadence-limit.md), the base itself is bounded in terms of the intervening ordinary additions.

## 1. An example with unequal gaps

For the [ten-step return in base 13](base13-one-run.md), the growth bits in time order are `0010000101`. Start a group at each one. There are $4,1,2$ ordinary additions in these groups. The table gives the two weighted carry sums per group defined below. The last column lists all bases making the first few layers integral, before checking digit ranges.

| Layer | $K$ | $L$ | Congruence on the base |
|---:|---|---|---|
| 1 | 19, 3, 5 | 1, 1, 1 | $b\equiv13\pmod{127}$ |
| 2 | 39, 3, 6 | 6, 2, 3 | $b\equiv13\pmod{16129}$ |
| 3 | 46, 2, 3 | 14, 2, 5 | $b\equiv13\pmod{2048383}$ |
| 4 | 33, 3, 3 | 23, 2, 4 | $b\equiv13\pmod{260144641}$ |
| 5 | 33, 5, 7 | 21, 1, 3 | $b\equiv13\pmod{33038369407}$ |

Five layers leave only 13 in $2\le b\le10^{10}$. Independently, equality of the buffered offsets at depths 55 and 56 gives 13 with **no prior upper bound**.

## 2. Columns and weighted sums

Use [opposite sums](end-recurrence.md) that close up in time. In group $i$ a growth is followed by $s_i\ge1$ ordinary rows. Read $i$ modulo $g$, the number of growths. Put $a_i=2^{s_i}$, $m=\sum_i s_i$ and $D=2^m-1$. A prime denotes the next layer inward.

In a growing addition write $e_i,f_i$ for the low incoming and high outgoing carries. The extra leading digit shifts the high side. Store its buffered output digit minus $f_i$ as $z_i$. For input sum $u_i$ the new offset is $z'_i=u_i-bf_i$. The low and high output digits at this depth therefore sum to

```math
(z'_i+bf_i+e_i-be_i')+(z_i+f_i).
```

Each ordinary row takes $q$ to $2q+c+r'-b(c'+r)$, where $c,r$ are the analogous ordinary carries. For any list $v$ of $s_i$ values let $V(v)$ be the sum weighted by descending powers of two, starting with $2^{s_i-1}$. The entries may exceed one. After the ordinary rows subtract $bf_{i+1}$ to obtain the next group's offset.

```math
\begin{aligned}
K_i &= a_i(e_i+f_i)+V(c+r'),\\
L_i &= a_i(e_i'-f_i)+V(c'+r)+f_{i+1},\\
z'_{i+1} &= a_i(z'_i+z_i)+K_i-bL_i .
\end{aligned}
```

At the empty cut $z_i=0$ and $L_i=1$. Indeed each ordinary outer pair has sum below $b$, so $c'=0$. A growing row has sum at least $b-1$. If $e_i'=0$ its output sum would be at least $b$, impossible for the next ordinary row. Thus $e_i'=f_i=1$ and the remaining contribution to $L_i$ is $f_{i+1}=1$. Always $0\le K_i\le4a_i-2$. The [Lean derivation](../formal/CadenceColumns.lean) starts with these digit equations.

## 3. Why two bases cannot share a repeat

Suppose two bases at distance $M>0$ fit the same $K,L$ at every layer. Write $x_{j,i}$ for the offset in the larger base minus the one in the smaller. The first row satisfies $x_{1,i+1}=a_i x_{1,i}-M$. If any entry were nonpositive, the next would be strictly smaller and this would continue around the cycle. A value above $M$ would strictly increase. Thus $0<x_{1,i}\le M$. Some $a_i\ge4$, so at least one entry lies strictly between zero and $M$.

Call an integer zero modulo the odd part of $M$ if multiplying it by some power of two makes it divisible by $M$. The first row cannot vanish this way. If $M$ divides $2^n x_{1,i}$, following the first-row equation around the cycle enough times supplies at least $n$ factors of two. This gives divisibility of $x_{1,i}$ itself by $M$, impossible at the strict entry.

Now work modulo this odd part. The same operation on every row gives its predecessor, since each $a_i$ is invertible.

```math
x_{j,i}\equiv a_i^{-1}x_{j+1,i+1}-x_{j+1,i}.
```

If both offset arrays repeat at $s<t$, the differences agree there too. Go back $s$ times. The row at $t-s$ now agrees with the zero row. Go back to row one for a contradiction. This proves [uniqueness](../formal/CadenceRepeat.lean) even if the remaining cuts differ. To compute the answer, solve the displayed cyclic equation around each layer, keeping the offsets affine in $b$. Its denominator divides $D$ per layer. Equating the two offset vectors determines $b$. The [slope proof](cadence-limit.md) rules out a zero coefficient vector.
