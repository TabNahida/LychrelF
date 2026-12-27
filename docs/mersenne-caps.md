# Exact tight streaks before and after a digit increase

**English** · [简体中文](mersenne-caps.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Let $b=2^L-1$ with $L\ge2$. Start with a positive integer and continue adding its base-$b$ reversal even after a palindrome. **Every finite maximum drops by one when the run must start just after a digit increase.** These two columns are exact for ordinary integers.

| Base | From an arbitrary start | Just after an increase |
|---|---:|---:|
| 3 | 5 | 4 |
| 7 | Unbounded | Unbounded |
| 15 | 15 | 14 |
| 31 | 9 | 8 |
| $2^L-1$, $L\ge6$ | 8 | 7 |

A gap includes every step up to and including the next increase. Let $s$ and $s'$ be the sums of the first and last digits at its two endpoints. Count a single digit twice. Put $c(1)=0$ and $c(s)=1$ for $s\ge2$. The [outer bound](five-pairs.md) on the number of steps $a$ is

```math
a+c(s)\le L+c(s').
```

Call a gap **tight** when equality holds. Every such gap starts with $s\le3$. The [short witnesses](mersenne-streaks.md) attain the first column in bases 3, 15, 31 and 63. For all $L\ge6$ the [arbitrary-center construction](isolated-centers.md) attains eight gaps at every width $D\ge70$. Drop the first gap of each witness to attain the second column. Conversely, any run longer than the first column would still exceed the second after removing one gap. In [base seven](mersenne-streaks.md) the finite construction already begins just after an increase. Its starting integer depends on the requested length.

## 1. Two tests immediately after growth

Write $(s,q,u,v,w)$ for the first five sums of opposite digits. When the previous width is at least five, these two implications always hold.

```math
\begin{aligned}
s<q,\quad q+1<b,\quad s\le3
 &\ \Longrightarrow\quad u+s\le b+q+1,\\
b\le v,\quad v+2\le u
 &\ \Longrightarrow\quad v\le b+w,\quad w+u\le2b+v .
\end{aligned}
```

On the growth step let $R_i,Z_i$ be the low and high output digits of old pair $i$, numbering from zero. The same input sum receives two carry bits. Hence the two digits differ by at most one, except for wrapping between 0 and $b-1$. The new leading 1 shifts the pairing. The sums after growth are $1+R_0,Z_0+R_1,Z_1+R_2,\ldots$.

For the first test take $b\ge5$. Since $s\le3$, the old outer sum was $b+s-1$ and $s-1\le Z_0\le s$. Thus $1\le R_1=q-Z_0\le b-2$ and $Z_1\le R_1+1$. Add $R_2\le b-1$.

For the second, $R_2\ge u-b+1$. The wrap to $Z_2=0$ would make $v<b$, hence $Z_2\ge u-b$. Now $v-b+1\le R_3\le v+b-u\le b-2$. Neither wrap is available. Adding $R_4$ to $Z_3$ gives the second line. This argument works for **any three consecutive interior sums**. See the [Lean proof](../formal/CapEdge.lean).

## 2. Excluding all starts after an increase

The [bit calculation](bit-coverage.md) covers every possible starting prefix of the indicated run with a regular language. It retains necessary conditions only. The counts below are numbers of candidate prefixes at each exponent.

| Tight gaps required | Pairs | $L=5$ | $L=6$ | Each $L\ge7$ |
|---|---:|---:|---:|---:|
| 9 | 5 | 17 | 0 | 0 |
| 8 | 5 | — | 42 | 26 |
| 6 | 4 | 55 | 45 | 31 |

In the first two rows every candidate violates one of the two tests. For example, $(1,0,2b-4,2b-8,2)$ fails $v\le b+w$ for $b\ge63$. For the short words we may use as many pairs as there are digits. Even when two pairs share digits, choosing the actual incoming carry from the lower columns makes each copy compute the correct sum.

If the previous width was four, the five sums must read the same in both directions. No prefix in the first two rows has this symmetry. If the previous width was at most three, the orbit reaches width four with at least six tight gaps left. The last row excludes all symmetric four-sum lists. This covers every positive width.

In bases 3 and 15 the [short-base check](../results/mersenne_short.json) uses the [finite obstruction tables](mersenne-streaks.md). At the respective maxima of 5 and 15, it leaves 11 four-pair and 114 seven-pair prefixes. Shorter widths have already been checked directly. To test growth into a prefix of length $d$, reconstruct only the first $d-1$ old pairs. Try the two choices for each incoming high carry, propagating the low carry exactly. No prefix survives. For example, every ternary candidate starts with $(3,4)$. The old outer sum would have to be 2, so $Z_0=0$ and $q\le2$.

## 3. Consequences for growth

Write $K$ for the finite maximum from an arbitrary start. It can occur only at times 0 or 1. A quiet step preceding such a run must take the outer sum from 1 to 2 or 3. This increases $c$ by one, so including that earlier step still gives a tight first gap. No quiet step can precede outer sum 1. A preceding increase is already excluded.

If $g=\ell_t-\ell_0$ increases occur in $t$ additions, every disjoint group of $K$ gaps after the first saves a step. Sum the gap inequalities, cancel the intermediate credits and add at most $L-c(s)$ unfinished steps from the starting outer sum $s$ of that gap. This gives

```math
Kt\le (KL-1)g+KL+K,\qquad
\liminf_{t\to\infty}\frac{\ell_t}{t}\ge\frac{K}{KL-1}.
```

The bounds are $15/59$ in base 15, $9/44$ in base 31 and $8/47$ in base 63. The ternary value $5/9$ agrees with the [cycle mean](growth-means.md). The finite streaks are sharp. Attainment of the long-term bound by an integer is a separate question.
