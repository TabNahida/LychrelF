# Five consecutive tight gaps and no sixth

**English** · [简体中文](five-gaps.zh-CN.md) · [Topic index](topics.md)

For the [four-pair bound](four-pairs.md) put $r=L-3$, $R=2^r$, $M=4R$ and $b=8R-3$, with $r\ge3$. Record sums $X=(s,q,u,v)$ at each increase. All local carries are determined by these four sums except the bit entering the fourth high column. We first choose that bit freely, then show what no choice can achieve.

## 1. A witness for every base in the family

Put $p=2^{L-6}$. Start at $(1,b-1,2b-10,22)$. Read each word from the left. Exponents on bits indicate repetition. Each of the first four words has length $L$, with one increase on the last step. In each resulting row $(s,q)=(1,b-1)$.

```math
\begin{array}{c|c|c}
h & u'& v'\\ \hline
1^{L-6}\,001101& 2b-10 & b-1\\
0^{L-6}\,010001& 2b-8 & b-1\\
0^{L-6}\,000111& 2b-9 & b-7\\
1^L & 112p-20 & 80p-27
\end{array}
```

The [prefix induction](../formal/FourSharp.lean) is short. For example, in the first row the first $j\le L-6$ steps, with $z=2^j$, give $(2z-1,b-1,2b-10z,24z-2)$. The six remaining steps involve only linear expressions in $p$. On forgetting the fourth pair, the first row is a closed walk. Its incoming word at pair three is $0^{L-4}1100$.

In the fifth gap, the first three quiet steps change $s$ to 3, 7 and 14. From 14 the first sum must double, with an optional extra one, exactly $L-3$ more times before it reaches the overflow range. The next step increases the length and leaves $s'\ge2$. This gap takes $L+1$ steps and is tight because the endpoint credit rises by one. A string of zeros works for the fifth word. This witness uses the free-carry graph. No integer is claimed to realize its whole sequence of chosen bits.

## 2. The third pair has little freedom

Suppose six consecutive gaps were tight. Index the seven states $X_0,\ldots,X_6$. The [first-pair estimate](../formal/FourCount.lean) forces $s=1$ at $X_1,\ldots,X_5$. In fact a tight gap starts with $s\lt4$. If it ends with $s'\ge2$, then $s'\ge4$, precluding a second tight gap. Between adjacent ones there are $L-1$ quiet steps. The first sum must reach $b$ immediately before growth. The [top-half argument](dyadic-cycles.md) then gives $q=b-1$ at $X_1,\ldots,X_4$. Call each of the first three gaps starting in that range a link.

Let $\delta_i=2b-u_i$. For a link from $X_i$, let $I$ be the binary integer formed by the $L-1$ high carries sent from the fourth pair to the third, so $0\le I\lt M$. Let $U$ be the third sum just before growth. The third pair sends high bits with value $M-3$ and receives low bits with value 1. During the leading $r$ ones its deficit doubles, less the bit supplied from inside, unless its sum sticks at $b-1$. The two final bits give

```math
\delta_i\ge8,\qquad
U\ge2b-3\quad\text{or}\quad
\left(\delta_i\le12,\ U+M\delta_i=6b+1+I\right).
```

If $\delta_{i+1}\ge8$, the large $U$ case cannot occur. Whenever $8\le\delta_{i+1}\le12$, substitution in the growth column gives just two cases.

```math
(\delta_i,I)=(8,12-\delta_{i+1})\quad\text{or}\quad
(10,16-\delta_{i+1}).
```

The end of the six-gap interval needs separate treatment. The gap from $X_4$ may send $M-4$ instead of $M-3$, in which case the leading ones still force $8\le\delta_4\le16$. If it sends $M-3$, then $q_5=b-1$ and the last tight gap gives $\delta_5\ge8$, so $\delta_4\le12$. Thus $\delta_4$ lies between 8 and 16 in either case. Working backwards gives $8\le\delta_3\le12$ and $\delta_1,\delta_2\in\lbrace8,10\rbrace$. See the [carry calculations](../formal/FourPrefix.lean) and the [penultimate gap](../formal/FourCount.lean).

## 3. The fourth pair gives a contradiction

For the first two links, $I\le8$ and the fourth pair receives the low word $M-3$. If its starting sum is at least $b-11$, that sum must be $b-1$. The leading zero high outputs and unit low inputs either keep it there or raise it to at least $2b-21$, too high for the remaining bits. The [last four columns in time](../formal/FourTail.lean) give the following consequences.

1. The increase into $X_1$ gives $v_1\ge b-11$. The first link gives $v_2\ge b-9$. Thus $v_1=v_2=b-1$.
2. Preserving this value through the first link requires $(\delta_1,\delta_2)=(10,8)$. The second link then forces $v_3\ge b-11$, $v_3\ne b-1$ and, if $\delta_3=9$, $v_3+1\lt b$.
3. In the third link, $\delta_4\le16$ allows only $I\le8$ or $\delta_3=9$ with $I\ge M-4$. The former would require $v_3=b-1$. The latter starts with a high output of one, impossible since $v_3+1\lt b$.

This proves the [exact five-gap threshold](../formal/FourPeak.lean). The bound concerns a consecutive sequence of equalities in the local inequality. The optimum mean growth on the full four-pair graph is a separate question.
