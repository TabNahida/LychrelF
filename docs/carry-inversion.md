# Recovering an unknown base from the carries

**English** · [简体中文](carry-inversion.zh-CN.md) · [Topic index](topics.md)

Suppose $T_b$ adds a positive integer to its base-$b$ reversal and $T_b^p(x)=bx$, with $p\ge2$. Keep just the $p$ rows of outgoing carry bits, in order from the most significant column to the units. **There is at most one pair $(b,x)$ with that record.** Even the base is recoverable. In particular, at fixed width $D$ and delay $p$, the search over all bases is finite.

For example, the two rows `011100` and `100011` give a ratio $(-27)/(-9)=3$. This recovers the ternary word `102120`, or 312 in decimal. Its next two values in decimal are 520 and 936.

## The column equation

Write $m=2^{p-1}$ and number columns $0,\ldots,D-1$ from the left. At column $i$ read the first $p-1$ bits as a binary integer $a_i$ with the earliest bit most significant. Call the last bit $u_i$. Use zeros outside the word.

Only the last addition grows the width. Indeed, a width-preserving addition ending in zero would require the outside sum to be at least $b$, causing overflow. At the last addition the outside sum must be $b$ and the leading digit of $x$ is one. At all earlier additions the two outer carries are both zero. Thus both outside codes are $(0,1)$.

Let $X_i$ be the initial digits and $y_i$ the sums of opposite digits just before the last step. For $j=D-1-i$, adding the two column equations at every earlier step gives

```math
y_i+b(a_i+a_j)=m(X_i+X_j)+a_{i+1}+a_{j+1}.
```

Each step doubles the previous sum before the carry correction, accounting for the chronological binary weights. The final output is the original word followed by zero, so $X_i=y_{i-1}+u_i-bu_{i-1}$ with $y_{-1}=0$. In particular $b=m(1+X_{D-1})+a_1$. A one-digit input forces $b=2m$ and $x=1$.

Define $w_i=mu_i+a_{i+1}$ inside the word, zero outside, $P_i=w_{i-1}+w_{j-1}$ and $Q_i=w_i+w_j$. Eliminate the digits and use $y_i=y_j$ to get, for $0\le i<D-1$,

```math
y_0=b,\qquad m(y_{i-1}+y_{i+1})+Q_i=y_i+bP_i.
```

## Reading the base halfway through

For $D\ge2$ start two integer recurrences at $A_{-1}=B_{-1}=B_0=0$, $A_0=1$.

```math
\begin{aligned}
 A_{i+1}&=A_i-m^2A_{i-1}+m^iP_i,\\
 B_{i+1}&=B_i-m^2B_{i-1}+m^iQ_i.
\end{aligned}
```

Then $m^iy_i=bA_i-B_i$. Stop at $t=\lceil D/2\rceil$ and let $j=D-1-t$. The first reflected equality $y_t=y_j$ yields

```math
b=\frac{B_t-m^{t-j}B_j}{A_t-m^{t-j}A_j}.
```

Since $m$ divides $P_0$, every $A_i$ for $i\ge0$ is one modulo $m$. The denominator is also one modulo $m$ and cannot vanish. Recover $y$ and then $X$ by the column equation. A proposed record still needs a valid integer base, valid digits and an exact carry replay.

## A uniform size bound

```math
b\le4D\,m^{\lceil D/2\rceil}.
```

The numerator alone suffices since the denominator is a nonzero integer. To bound $U B_{i+1}+V B_i$, substitute one step. This contributes $U m^iQ_i$ and changes the coefficients to $(U+V,-m^2U)$. The quadratic form $E(U,V)=m^2U^2+UV+V^2$ is multiplied by exactly $m^2$. If $E\le(4m^2-1)s^2$, completing the square gives $|U|\le2s$. Also $Q_i<4m$.

At even width start with $(1,-m)$ and $s=1$, giving $t$ contributions of at most $8m^t$ each. At odd width first extract $m^{t-1}Q_{t-1}$ and start with $(1,-2m^2)$ and $s=m$. This gives one contribution bounded by $4m^t$ and $t-1$ others bounded by $8m^t$ each. Both totals are $4Dm^t$.

Lean proves the [column equations](../formal/RecoverColumns.lean), [fraction](../formal/RecoverFraction.lean), [uniqueness](../formal/RecoverUnique.lean) and [bound](../formal/RecoverBound.lean). See [the short shifts](short-shifts.md) for sharp results and [the enumeration](carry-census.md) for two independent implementations.
