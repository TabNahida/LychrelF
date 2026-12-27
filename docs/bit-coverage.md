# How 54 finite automata cover every exponent

**English** · [简体中文](bit-coverage.zh-CN.md) · [Topic index](topics.md)

This is the computational part of the [exact streak bound](mersenne-caps.md) for $b=2^L-1$, $L\ge5$. Use one binary digit of each sum per letter, low bit first. The exponent is the length of a word. By checking languages we can handle all exponents without a cutoff.

## 1. From one tight gap to its successor

Take two successive tight gaps following an increase. Let $s,y$ be the outer sums at their starts. Both lie in $\lbrace 1,2,3\rbrace$. The allowed pairs are $(1,1),(1,2),(1,3),(2,2),(2,3),(3,1)$. Write $d=[s\ne1]+[y=1]$, $t=L-d$, $P=2^t$, $C=2^d$ and $B=CP=b+1$. There are $t$ additions of unchanged length before growth.

At the boundary between two pairs record $(a,f,i,j,z)$. The first two entries are the $t$ high and low carries in time order, earliest bit most significant. The next two are carries at growth. High carries travel outward and low carries inward. The last entry is the high digit just emitted at growth, which will be paired with the next low digit.

At the first boundary $f=0$, $j=1$, $z=y-1+i$. Immediately before growth the outer sum is $Ps+a=b+y-1$. Since $0\le a<P$, this gives the six pairs above and $a=P-1$ if $y=1$, otherwise $a=y-2$.

Call the second sum $q$. The preceding growth implies $s-1\le q<b+s$. The [first carry word](../formal/FifthHead.lean) and the [next column](../formal/FifthFork.lean) then give the following necessary lists, also [checked in Lean](../formal/CapLane.lean).

```math
\begin{array}{c|l}
s & q\\ \hline
1 & 0,1,2,3,b-1\\
2 & 1,2,3,4,5,6,7\\
3 & b-1
\end{array}
```

## 2. One more pair

Call the sum of that pair $x$ before the gap and $x'$ after it. Let the next boundary be $(h,F,I,J,Z)$. The sum $U$ just before growth and the low output digit $R$ at growth satisfy

```math
U=Px+h+f-b(a+F),\quad
Z=U+I-bi,\quad R=U+j-bJ,\quad x'=z+R .
```

Set $S=a+F+i$, $T=S+h+f+I$. Then $x=C S+\delta$ with $Z=P\delta+T$. Since $0\le T<4P$ and $0\le Z<b$, one only needs $-3\le\delta<C$. Read the additions bit by bit, including a correction at bit $t$. The two output digits must lie in $[0,b-1]$. In particular an all-ones digit is illegal.

The [C++ generator](../scripts/mersenne_caps.cpp) computes $R$ by using the same inputs as for $Z$ with the changed growth carries. The [Python verifier](../scripts/mersenne_caps.py) instead adds $j-I+b(i-J)$ directly to $Z$.

## 3. When can high and low carries differ?

Take the last $r$ unchanged-length steps, $1\le r\le t$. For this paragraph use $P=2^r$ and truncate the four carry words $a,F,h,f$ to those low $r$ bits before forming $S,T$. If $Q$ is the sum at the beginning of this suffix, the same calculation gives

```math
Z+B S=P Q+T.
```

At its first step the two incoming bits are the high bits of $h,f$. If the outgoing bits differ, they copy the corresponding incoming bits and $Q=b-1$. When the incoming bits differ, the outputs differ **exactly** in the following cases.

```math
\begin{array}{c|c|c}
S & T & Z\\ \hline
P-1 & P\le T<2P & Z\ge B-P\\
P   & 2P\le T<3P & Z<P
\end{array}
```

Indeed a split puts exactly two ones among the four leading bits, so $P\le T<3P$. Substitute $Q=b-1$ in the equation. The range $0\le Z<B$ leaves precisely the two rows. Conversely each row forces $Q=b-1$. The [Lean lemma](../formal/CapTie.lean) proves both directions. The last column means that the unread high part of $Z$ is all ones or all zeros. An empty high part passes either test.

## 4. Certifying the coverage

Let $D(n,k,s)$ cover the first $k$ sums at the start of $n$ tight gaps with initial outer sum $s$, immediately following an increase. The alphabet gives bits of sums 2 through $k$. Read $L$ ordinary letters and a terminal vector for bit $L$. Start with the second-sum lists for $n\ge2$.

For $3\le n\le9$ and $3\le k\le\min(5,n)$, build the first transition to each $y$ from the six allowed pairs. Each time a column is added, require the **output** prefix at depth $j$ to lie in $D(n-1,\min(j,n-1),y)$. Restrict the second sum at both ends. The unused columns supply free inner carries, so the procedure can retain extra candidates. Induction on $n$ shows it covers every true run.

C++ projects onto the source letters, determinizes and merges equivalent states. Python rebuilds the transitions without this merging. It checks that every accepting path is included in the stored automaton by exploring the reachable product. The [54 automata](../results/mersenne_caps.dfa) have 5,896 states. The [check](../results/mersenne_caps.json) visits 361,390 product states.

For the final three tests, every reachable cycle outside the dead state is a single repeated letter with no other live exit. A repeated 1 from bit $m$ up to bit $L-1$ contributes $2^L-2^m$. Thus each accepting path gives an affine form in $2^L$ at a single exponent or on a whole ray. The verifier checks the [two inequalities and symmetry exclusions](mersenne-caps.md) on each such domain by sign and slope.

[Lean and Nanoda](../results/mersenne_caps_lean.json) check the local equations, the two post-growth tests and the [counting implication](../formal/CapCount.lean) from `Coverage` to the digit bound at starting widths at least ten. The language computation supplies `Coverage`. It and the separate short-width computation are outside the kernels.

```sh
xmake -b five_pairs
xmake -b mersenne_caps
python3 scripts/mersenne_caps.py --search --lean
python3 -m unittest tests.test_mersenne_caps
```
