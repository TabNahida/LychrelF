# Bounding the base without bounding the middle

**English** · [简体中文](cadence-limit.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix a number $p$ of reverse-and-add steps and an upper bound $w$ on the two outer fixed words. **Only finitely many bases** admit a return of the following form, even when the number of growing blocks and the sizes of the fixed words between them can vary. No avoidance of palindromes is assumed.

```math
W(k)=X_0 U_1^k X_1\cdots U_l^k X_l,\qquad T_b^p W(k)=W(k+h).
```

Each $U_i$ is nonempty, $l,h\ge1$, and for every sufficiently large $k$ the words are canonical and the identity holds. The lengths of $X_0,X_l$ are at most $w$. A simple uniform bound is

```math
J=w+(p+1)(p^2+1),\qquad b\le 12\cdot2^{(p+1)J}.
```

This bound is coarse. It extends the [single-run finiteness argument](one-run-base-bound.md) to arbitrary returning words. It implies that with a fixed step count and unbounded bases, at least one of the two outer fixed words must become arbitrarily long. It gives no uniform limit on the word lengths at a fixed base.

## 1. A repeat near the ends

Restrict to parameters divisible by $h$ and replace each $U_i$ by $U_i^h$. The length gained in one round is now $g=\sum_i |U_i|$ with $1\le g\le p$. Let $P$ be a common period of the two outside repeated words, taking their least common multiple in length. In particular $1\le P\le p^2$. With one growing word we can take $P=g$.

Pass to an unbounded sequence of parameters with the same growth schedule. At any fixed depth only finitely many digits and carry bits occur. Successively retain an infinite subsequence agreeing through each depth, then take the diagonal limit. The resulting streams satisfy all local additions. Their opposite sums at time zero and time $p$ agree because both outside words in the identity agree to arbitrarily large depth. The initial sum stream is periodic from depth $w$ onward.

On a periodic segment, each column acts on its incoming carry by a constant map or the identity. After one period the low carry is periodic. The high carry runs in the other direction. If two high carries one period apart differed, every map between them would have to copy its input, forcing equality. Ordinary output digits then repeat. A growth shifts the high output by one place. In every phase, the start of periodicity therefore moves inward by at most $P+1$. The [stream proof](../formal/CadenceMargin.lean) gives equal cuts at

```math
s=w+p(P+1),\qquad t=s+P\le J.
```

## 2. Three types of growth schedule

**Adjacent growths.** Write $q$ for the outer pair sum. A growth sends $b-1$ to $b$ or sends $q\ge b$ to $1+q-b$. Two consecutive growths therefore force a growth with output sum one, possibly on the third step. Starting from one, $r$ ordinary additions yield at most $2^{r+1}-1$. The next growth needs at least $b-1$. Hence $b\le2^{r+1}$ for some $r\le p-g$. See the [endpoint proof](../formal/CadenceEnds.lean).

**Alternating growths.** For $b\ge5$ use the [four-count bound](rim-radix.md), which gives $b\le1+3g\cdot2^t$. Smaller bases already satisfy the claimed bound.

**Other schedules.** Use the [weighted equations](cadence-radix.md) with $m=p-g$ ordinary additions. The next section proves the stronger estimate

```math
b\le6(2^s+2^t-2)(2^m-1)^t.
```

Using $s<t\le J$ and $g,m\le p$ in these three estimates proves the uniform bound.

## 3. The integer bound for a nonalternating record

Let $D=2^m-1$ and $M=D^t$. Solve for the offsets $z_{j,i}$ as affine functions of the base, through depth $t$. Around each time cycle the coefficient product is $D+1$, so [clearing one factor of $D$ per layer](../formal/CadenceTurn.lean) suffices. Write

```math
M z_{j,i}=b X_{j,i}+Y_{j,i},\qquad X_{0,i}=Y_{0,i}=0.
```

The integer coefficients $X$ satisfy exactly the [difference equations](../formal/CadenceLift.lean) for a base difference of $M$. By the [nonrepetition argument](cadence-radix.md) their rows at $s,t$ differ. The remaining terms satisfy

```math
Y_{j+1,i+1}=a_i(Y_{j+1,i}+Y_{j,i})+M K_{j,i},
\qquad 0\le K_{j,i}\le4a_i-2.
```

If the absolute values at depth $j$ are at most $N$, take an entry of maximum absolute value $B$ at depth $j+1$. Then $a_i B\le B+a_i N+(4a_i-2)M$. Since $a_i\ge2$, we obtain $B\le2N+6M$. Induction gives

```math
|Y_{j,i}|\le6(2^j-1)M.
```

At an index where $X$ differs, equality of the offsets forces $b$ times a nonzero integer to equal the difference of the two $Y$ values. This proves the [stated bound](../formal/CadenceBound.lean). The [dual replay](../results/cadence_lean.json) covers the column, endpoint and periodic-stream arguments. The subsequence passage from digit words and the combination of cases are mathematical arguments on this page.
