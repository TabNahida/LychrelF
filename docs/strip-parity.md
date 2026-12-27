# Why the parity of the periods changes the ceiling

**English** · [简体中文](strip-parity.zh-CN.md) · [Topic index](topics.md)

Consider [one reverse addition](strip-limits.md) in base $b\ge3$. Let $X,Y$ be its two proposed output words, of coprime least periods $u,v\ge3$. Put $w=uv$. In a match of $m$ pairs the carry bits obey

```math
0\le q_i=X_i+b c_{i+1}-c_i=Y_i+b d_i-d_{i+1}\le2b-2.
```

For odd $w$ and $b\ge4$ the [general finite obstruction](strip-periods.md) already gives $m\le w+2(u+v)-3$. In the other cases we prove the stronger inequality $m\le w+u+v-3$. Suppose to the contrary that $m\ge w+u+v-2$.

## 1. Reduce the alphabet

The Chinese remainder theorem puts any prescribed phases of both words at the same position before $w$. From that position we have at least $u+v-1$ consecutive valid pairs. Compare the two copies beginning at 0 and $w$. Their initial carry states differ, since otherwise we could loop forever in contradiction to [the common factor theorem](strip-obstruction.md).

Write $\Delta c_i=c_{w+i}-c_i$ and similarly for $d$. In the overlap $b(\Delta c_{i+1}-\Delta d_i)=\Delta c_i-\Delta d_{i+1}$. The right side has absolute value at most two. Thus the two differences swap places at every step. Whenever $\Delta c_i\ne0$, the two values of $c_i$ force $X_i=Y_i$ by the column equation. Some equality therefore occurs at 0 or 1.

For $b\ge4$ every cross-pair of digits differs by at most one or consists of the two extremes $0,b-1$. Together with a shared digit and nonconstancy, this leaves two consecutive digits or just the two extremes. In the latter case equality of $c_i,d_i$ is invariant and implies $X_i=Y_i$. It cannot hold, since all phase pairs occur. For unequal carries the bounds on $q_i$ force $(c_i,d_i)=(1,0)$ for $Y_i=b-1$ and $(0,1)$ for $Y_i=0$. That would close the loop at $w$. See [FareyAlphabet](../formal/FareyAlphabet.lean).

For $b=3$ reuse the [ternary triple classification](strip-obstruction.md) on all phase pairs. In particular, an extreme pair $0,2$ would force either an alternating word, a period dividing four on both sides, or the incompatible gap conditions in the pulse case. The first option violates the least periods, the second violates coprimality. The gap comparison needs at most the shorter return distance plus one pair, so these finite windows suffice. [FareyLocal](../formal/FareyLocal.lean) supplies the exact lengths.

## 2. Exactly one carry changes

Now both words use the same two consecutive digits. Hence $d_i=c_{i+1}$ and $Y_i-X_i=d_{i+1}-c_i$. With $c_m=d_{m-1}$ and $c_{m+1}=d_m$ this becomes

```math
Y_i-X_i=c_{i+2}-c_i.
```

If both initial bits changed at $w$, the two words would agree for their first $u+v-2$ positions. Sum $X$ over the $u$ windows of length $v$ starting at $0,\ldots,u-1$. This gives $v$ times its period total. The first $u-1$ windows agree with $Y$ throughout and the last one differs by at most one unit. Hence the totals over $w$ differ by at most one. They cannot agree since an equal average would have denominator dividing both $u$ and $v$, yet lie strictly between consecutive integers.

Thus the totals differ by exactly one. Telescoping gives $(c_w+d_w)-(c_0+d_0)$, an even number if both bits changed. This proves [exactly one change](../formal/FareyParity.lean).

If $w$ is even, sum separately over each parity. The sampled periods divide $u/\gcd(u,2)$ and $v/\gcd(v,2)$, still coprime. One sampled word runs through every digit of its odd period. The same average argument gives a nonzero difference on **both** parities. This would change both bits, a contradiction.

## 3. Odd periods in base three

Reverse the finite match and swap sides if necessary so that $u<v$. Complement both words and carries if needed to put $X,Y$ in $\lbrace0,1\rbrace$. Exactly one parity of $i$ has $\Delta c_i\ne0$. The first $2u$ positions lie in the overlap, so this parity visits every residue of $X$.

**Zeros in $X$ are isolated.** At a zero on this parity, one copy has $c_i=1$, so both copies have $c_{i+1}=1$ by $q_i\ge0$. One copy has $c_{i+2}=0$, forcing $X_{i+1}=1$ there. The only possible missing next column is $i=2u-1$ with $v=u+2$. If $X_{2u}=0$, the first copy forces $Y_{2u}=0$, hence $Y_{u-2}=0$. At this earlier position the digits agree, giving consecutive zeros at $u-2,u-1$, already excluded. See [FareyLane](../formal/FareyLane.lean).

**Successive zeros in $X$ are an odd distance apart.** For an even distance $g=2k$, sample $k+1$ letters at stride two from the first zero and then from one position later. Their sums are $k-1$ and $k+1$. The carry equation makes the corresponding sum on $Y$ differ by at most one. All alignments occur, so every such sum on $Y$ equals $k$. Sliding by two forces period $g+2<v$, impossible.

**The same distance rule holds for $Y$.** Let $A_i$ be the parity of the distance to the next zero of $X$, allowing distance zero. Then $X_i=A_i+A_{i+1}$. In any aligned window put $B_i=A_i+c_{i+1}-c_i$. We have $Y_i=B_i+B_{i+1}$, and $B_i\ge0$ whenever $A_{i+1}=0$ by the lower bound on $q_i$.

If $Y$ has an even zero distance $g$, align the first zero at 0 with $A_1=A_{g+2}=0$. Such a phase exists because $A$ contains `00` and avoids `11`. One of the two adjacent choices for the first zero works for the other index. The alternating sum of $Y$ from 0 through $g$ gives $B_0+B_{g+1}=-1$, contradicting nonnegativity. See [FareyTilt](../formal/FareyTilt.lean).

Both words are therefore sums of adjacent bits of periodic words of the same respective periods. Both period totals are even, in contradiction to a single carry change. This completes the [ternary bound](../formal/FareyTernary.lean).
