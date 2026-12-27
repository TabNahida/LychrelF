# All one-digit shifts in Mersenne bases

**English** · [简体中文](mersenne-shifts.zh-CN.md) · [Topic index](topics.md)

Let $b=2^q-1$ with $q\ge2$. For every positive $y$ and any delay $p$, the equality $T_b^p(y)=by$ holds in exactly the following cases. Reversal uses ordinary digits and no padding.

| Delay | Start | Allowed digit string for $C$ in base $b$ |
|---|---|---|
| $p=1$ | $y=(b^2-1)C$ | Palindrome of zeros and ones with all runs of length at least two |
| $p=q$ | $y=b(b^2-1)C$ | Same condition with every run of length at least three |

Every longer-delay solution therefore has an immediate predecessor $x=y/b$ with $T_b(x)=y$. The shortest such chain uses $C=(111)_b$. In base three the decimal values go from 104 to 312 in one step and to 936 in two more. The first palindrome occurs at step 16, so these shifts need not certify a Lychrel number.

## Why the intervening delays vanish

There is a more general restriction. In any base $b\ge2$, if a delay $p\ge2$ works and $2^{p-1}$ divides $b+1$, then $b+1=2^p$. Hence **no odd base above three admits a two-step shift**.

Write $m=2^{p-1}$ and let $d$ be the units digit of the start. The [outer-column equation](shift-rigidity.md) is $b=m(1+d)+A$, where $0\le A<m$ codes high carries from the second column. Under the divisibility hypothesis $A=m-1$. There must be a second column, since otherwise these carries are all zero.

At the second pair, let $h\le1$ be the high digit, $k$ the low digit and $z$ the pair sum just before the final addition. The next two carry codes $C',F'$ are both less than $m$. The weighted column equation is

```math
z+b(m-1+F')=m(h+k)+C'.
```

If $F'>0$, the left side is at least $bm+z$. For $h=0$ the right side is below $bm$. For $h=1$ the final high carry requires $z\ge b-1$, again too large. Thus $F'=0$. At the last of the earlier additions the outgoing high carry is one and the outgoing low carry is zero. Their common input sum must be $b-1$, with incoming carries one and zero, respectively. The output sum $z$ remains $b-1$. The final low incoming carry is one, so its output $d$ vanishes. This gives $b=2m-1$.

For a Mersenne base the outer equation gives $p\le q$. All eligible powers of two divide $b+1$, so any delay above one must be $q$.

## Recovering a predecessor

At delay $q$ set $m=2^{q-1}$, $n=b-1$ and $a=m-1$. Record the current high digit, previous low digit, earlier high and low carry codes, and final high and low carry bits. The codes put earlier additions in more significant bits. The following six states and their complements contain every successful path. A bar complements the six coordinates against $(n,n,a,a,1,1)$. The last two columns give the current low digit and the carry for a reconstructed single addition.

| State | Coordinates | $\to$ | $d_i$ | $c_i$ |
|---|---|---|---|---|
| $A$ | $(1,0,0,0,1,0)$ | $B$ | 0 | 0 |
| $F$ | $(1,1,0,0,1,1)$ | $B$ | 0 | 0 |
| $E$ | $(0,1,0,0,0,1)$ | $G,A$ | 0 | 0 |
| $G$ | $(0,0,0,0,0,0)$ | $G,A$ | 0 | 0 |
| $B$ | $(0,0,a,0,0,1)$ | $C$ | $n$ | 1 |
| $C$ | $(n,n,a,0,0,1)$ | $\bar E,\bar F$ | $n-1$ | 0 |

Take the complement of each arrow for the other six states, replacing $(d_i,c_i)$ by $(n-d_i,1-c_i)$. The path starts at $A$ and ends at $E$. [MersenneCuts](../formal/MersenneCuts.lean) derives these restrictions from the column equations, and [MersenneFlow](../formal/MersenneFlow.lean) removes branches that die within two further columns. At each retained transition with high digit $h_i$ the last two columns satisfy

```math
d_{i+1}+h_i+c_i=d_i+bc_{i+1}.
```

These are the ordinary column equations for adding $y/b$ to the reversal of $y$. The starting low digit is zero, so this reversal equals the reversal of $y/b$. This proves the [predecessor theorem](../formal/MersenneClock.lean). Apply the [duration test](shift-duration.md) to that predecessor. Its extra step has multiplier $1+(b-1)2^q=b^2$, which gives precisely the second row of the classification.

At width $D$ the long-delay count is $B_3(\lfloor D/2\rfloor-3)$ using the [budget recurrence](decimal-tenfold.md). Relative to the first row, each run requires one extra digit, and there is a final zero. This raises the cost of each half-list entry from two to three. The first nonempty width is six. See the [all-delay theorem](../formal/MersenneAll.lean) and [verification instructions](pal-shift.md).
