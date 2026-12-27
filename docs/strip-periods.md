# Which two least periods can face each other after one addition?

**English** · [简体中文](strip-periods.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** In every base $b\ge3$, two nonconstant output strips can repeat together to arbitrary depth **exactly when their least periods share a factor greater than one**. A 6-cycle can face a 10-cycle. A 3-cycle cannot face a 5-cycle indefinitely. In base two even 2 and 3 can coexist.

## 1. How to read the digits

Add a positive integer to its ordinary digit reversal. Keep the slots of the input, leaving out any extra leading carry. From two reflected slots read toward the center on both sides. Write $L_i$ for the low digit and $H_i$ for the high digit, starting at $i=0$. Only disjoint pairs count. The two infinite periodic words describe the proposed output patterns. Each actual integer displays a finite prefix of each.

For $u,v\ge2$ let $u'=u/\gcd(u,2)$ and $v'=v/\gcd(v,2)$. For any length $m$ satisfying

```math
m\ge uv+2(u'+v'-1),
```

some addition displays two such prefixes of least periods $u,v$ if and only if $\gcd(u,v)>1$. Here the least periods refer to the full periodic words. On the positive side one can use the **same** pair of words for all $m\ge1$. The input can have exactly $2m+6$ digits, with no output overflow. On the negative side even one segment of this length is impossible, at any depth. The [finite bound](../formal/RibbonFinite.lean) can be attained to within one column.

The [integer examples](../results/strip_periods.json) start after two outer pairs. Read the low word from right to left. In the last row $3\cdot5+2(3+5-1)=29$, so 28 is exact. The [exact limit theorem](strip-limits.md) gives the maximum for every coprime pair, including smaller bases and alternating words.

| Base | Low word | High word | Pairs shown | Arbitrarily long? |
|---:|---|---|---:|---|
| 10 | `211101` | `1111111210` | 32 | Yes |
| 3 | `01` | `01010200` | 16 | Yes |
| 2 | `001` | `01` | 12 | Yes |
| 4 | `211` | `11122` | 28 | No |

## 2. Consequence for Lychrel searches

Consider any template with at least two growing words, arbitrary separators and fixed outer ends. For a return after any positive number of additions, take just its last addition. Reflected positions in the **outermost two** growing words then overlap for unbounded length. Ignoring at most one overflow digit can change the phases but preserves the least periods. Thus two nonconstant outer words must pass this test in every base $b\ge3$. The test applies even with additional growing words in the middle.

This strengthens the [unequal length test](coprime-overlap.md) when, for instance, two equal-length blocks of six digits have least periods two and three. That earlier result still handles a constant shorter block and includes base two. Passing the new test proves local compatibility in one addition. To obtain a Lychrel number one must also prove a return or another permanent obstruction to palindromes.

## 3. Constructing all admissible pairs

Let $q_i$ be the common sum of the two reflected input digits. Let $c_i$ be the carry entering the low slot, and $d_i$ the one leaving the high slot. Then

```math
q_i=L_i+b c_{i+1}-c_i=H_i+b d_i-d_{i+1},\qquad 0\le q_i\le2b-2.
```

Assume $\gcd(u,v)>1$. Put $P_i=1$ if $u>2$ and $u$ divides $i$, and zero otherwise. Put $Q_i=1$ if $v>2$ and $v$ divides $i+1$, and zero otherwise. Let $z_i=1$ except that $u=2$ uses $i\bmod 2$ and, if only $v=2$, use $1-(i\bmod 2)$. Define

```math
\begin{aligned}
a_i&=P_i+Q_i,& c_i&=a_i,& d_i&=a_{i+1},\\
L_i&=z_i+P_i-P_{i+2},&
H_i&=z_i+Q_{i+2}-Q_i,\\
q_i&=z_i+b a_{i+1}-P_{i+2}-Q_i.
\end{aligned}
```

The common factor cannot divide consecutive integers. Hence $a_i\le1$ and $P_{i+2}+Q_i\le z_i$. This proves the column equations with outputs in $\lbrace0,1,2\rbrace$. For $u>2$ the low word reaches 2 at index zero and only at multiples of $u$. For $v>2$ the high word reaches 2 at $v-3$ and only at that residue modulo $v$. A prescribed period two gives literal alternation. This proves [minimality](../formal/RibbonBuild.lean).

To make a real integer, take opposite input sums from outside to inside in the order below. Split each sum into two digits, placing the initial one in the leading slot.

```math
1,\quad b c_0,\quad q_0,\ldots,q_{m-1},\quad b d_m .
```

The second pair fixes the low entering carry and the last fixes the high carry at the inner end. [The formal embedding](../formal/RibbonEmbed.lean) proves the result using ordinary digit division. For the binary example the six sums `210020` restore the starting state $(c_0,d_0)=(0,1)$ and can be repeated forever.

## 4. From a finite segment to an infinite one

Compare the carries with their translates by $w=uv$. Both copies display the same two digits at each common position. Subtracting the column equations for $b\ge3$ shows that equality of the low carries is equivalent to equality of the next high carries, and conversely for the other side. Unequal low carries require equal output digits.

If either initial carry differs, the words agree on one parity for $u'+v'-1$ consecutive samples. The two sampled periods divide $u'$ and $v'$. For coprime $u,v$, the [periodicity lemma](../formal/RibbonWindow.lean) makes both sampled words constant. At least one original period is odd, so this covers every residue of that word, a contradiction. Thus the carries close at $w$ and the first $w$ columns repeat forever. The [infinite obstruction](strip-obstruction.md) rules this out.
