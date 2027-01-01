# Most parents of a decimal integer with many parents are roots

**English** · [简体中文](decimal-proportion.zh-CN.md) · [Topic index](topics.md)

Write $T(x)=x+R_{10}(x)$ on positive integers. Fix a target $N$. Let $P$ count **different** positive integers $y$ with $T(y)=N$, and let $E$ count those $y$ that are themselves $T(x)$ for some positive $x$. A root has no such $x$. Neither earlier width is prescribed.

**Theorem.** Write $F_0=0,F_1=1$ and $F_{k+2}=F_k+F_{k+1}$. For every integer $k\ge0$ the following [integer bound](../formal/ShareGlobal.lean) holds

```math
P\le 2^k\quad\Longrightarrow\quad E\le F_{k+2}.
```

With exactly $2^{20}$ parents at least **1,030,865** are roots. At most one of these can be a palindrome because a palindrome $y$ satisfies $T(y)=2y$. The [older maximum](decimal-parents.md) fixes the number of digits of $N$. This theorem works at any width and measures how much of the family can have a second generation.

The power of $P$ in this result is **optimal**. For $P\ge1$, choosing the least possible $k$ gives

```math
E=O(P^\beta),\qquad
\beta=\log_2\!\left(\frac{1+\sqrt5}{2}\right)\approx0.694242.
```

For every $m\ge0$ an [explicit target](../formal/ShareLower.lean) has $P=6\cdot2^m$ and $E\ge F_{m+3}$. Write two twos, then $m$ ones, then the digit $2(m\bmod2)$, then $m$ ones and two twos. This proves optimality of the exponent. The exact maximum for each cap $2^k$ over unrestricted targets is left open.

## 1. An exact maximum for a prescribed middle

Fix a nonempty list of opposite digit sums from the outside in, then an arbitrary decimal middle $V$, possibly empty. The first digit must be nonzero. All resulting numbers have the same image under $T$. For this family alone the maximum of $E$ when $P\le 2^k$ is [exactly](../formal/ShareMaximum.lean) $F_{k+2}$.

For equality, prescribe $k+1$ sums, all equal to 1, and the single central digit $(k+1)\bmod2$. The first pair is forced to be $1,0$ and the others are free to swap. For $k=2$ the four starts are `1001110`, `1011010`, `1101100` and `1111000`. Three have a parent. Other parents of their common target may exist at another width.

More precisely, a pair sum $q$ allows $\min(q+1,19-q)$ ordered splits. At the first pair it allows $\min(q,19-q)$. Let $b$ count positions with exactly two choices, and $j$ those with at least three. For any fixed middle the [two bounds](../formal/ShareBound.lean) are

```math
P\ge 2^b3^j,\qquad E\le 2^j F_{b+2}.
```

To convert this to a bound in $k$, replace two factors of 3 by three factors of 2. This decreases the lower bound for $P$ and cannot decrease the upper bound for $E$, since $4F_t\le F_{t+3}$ for $t\ge2$. If one factor of 3 remains, allow two extra binary places and use $2F_t\le F_{t+2}$.


## 2. Why Fibonacci numbers appear

For $T(x)=y$ write $r$ for the next opposite sum in $x$. Write $(H,C)$ and $(h,c)$ for the outer and inner carry bits. For high digit $a$ and low digit $d$ in the output of this column pair we need

```math
r+h=10H+a,\qquad r+C=10c+d.
```

If $x$ and $y$ have the same width, $a+d=q$ is specified. There is at most one continuation except for $q=9$, where there can be two. At the first pair at most one survives the positive leading digit test, and sum 1 cannot occur. This gives at most $2^{j'}$ possibilities where the prime excludes the first pair.

If $x$ is shorter, $y$ starts with 1. Store its last digit $d$ and begin at $(H,C)=(1,0)$. For the next pair $(a,b)$ of $y$ with $a+b=q$, use the equations above with the **stored** $d$. Pass $(b,h,c)$ inward. Each choice of $h$ allows at most one continuation. The [residue identity](../formal/ShareStep.lean) is

```math
R=d+H-C,\qquad R'=b+h-c,\qquad R+R'\equiv q\pmod{11}.
```

Call two states linked if their residues agree and their high carry bits differ. Two successors of a single state are linked. For a fixed split ($q=0,18$), the successors of linked states remain linked if both exist. For $q=1$ or $17$, branching requires $R\equiv H$ or $R\equiv H+8$, respectively. At most one member of a linked pair can then branch.

Bound the number of successful continuations from one state by $A$ and their sum from a linked pair by $B$. Start at $(1,2)$ for a fixed middle. Work outwards. One split leaves the bounds unchanged, two splits give $(B,A+B)$, and three or more give $(2A,2B)$. These [updates](../formal/ShareLimits.lean) preserve $A\le B\le2A$. The six states in the [equality proof](../formal/ShareSharp.lean) realize the Fibonacci recursion on the all-one sums.

At the outermost pair, a unique positive split allows at most one width of $x$. With two positive splits, add the equal-width bound $2^{j'}$ to the shifted bound $2^{j'}F_{b'+2}$ and use $1+F_{b'+2}\le F_{b'+3}$. Otherwise doubling suffices. This proves the family bound even when the two routes overlap.

## 3. Counting both widths of $y$ together

A target [fixes the sums](../formal/ShareWidths.lean) at each width. When both widths occur, the shorter group has outer sum 11 and hence eight positive splits. No member starts with 1, so only the equal-width route from $x$ occurs. Reserving three binary positions for the eight splits bounds its contribution by $F_{k-1}$. The larger width has **strictly** fewer than $2^k$ members, giving [the refined bound](../formal/ShareMixed.lean) $2F_k$. Their sum is $F_{k+2}$.

## 4. Checks and scope

[Counts](../results/decimal_proportion.json) · [Kernel checks](../results/decimal_proportion_lean.json)

[C++](../scripts/decimal_proportion.cpp) used direct addition on all positive inputs below a billion. [Python](../scripts/decimal_proportion.py) reconstructed the counts from carry states. They agree on 92 strata of fixed families and 15 caps for entire targets. Among attainable targets below a billion, 41 have both widths. The largest $E$ there is 10, first at $N=239929932$ with $P=800$.

Lean and Nanoda each checked 4,273 declarations and rejected the damaged proof. The kernel results are integer inequalities. The exponent follows from the growth of the Fibonacci sequence. Neither a high root count nor a shared image rules out a future palindrome.

```sh
xmake -b decimal_parents
xmake -b decimal_proportion
python3 -I -B scripts/decimal_proportion.py --full
python3 -I -B scripts/decimal_proportion.py --lean
```
