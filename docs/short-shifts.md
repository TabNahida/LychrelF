# How short can a shift be?

**English** · [简体中文](short-shifts.zh-CN.md) · [Topic index](topics.md)

A shift of delay $p$ means $T_b^p(x)=bx$ with $x>0$. Allow the base to vary. For $p\ge2$ the shortest nonpalindromic input has **six digits for two steps and five digits for every longer delay**. Requiring no palindrome at any time from 0 through $p-1$ changes the answer to **six digits for every delay**, with exactly one minimizer across all bases.

Use $m=2^{p-1}$ throughout. The six-digit minimizer with no earlier palindrome is

```math
b=2m-1,\qquad x=[1,0,b-1,b-2,b-1,0]_b .
```

This is a finite statement. For example $p=2$ gives $312$ in decimal. In base three it reaches $936$ in two additions, then eventually hits a palindrome at step 15. The [infinite-orbit test](shift-rigidity.md) needs stronger hypotheses.

## Why four places cannot suffice

Use the [carry notation](carry-inversion.md) and put $K=1+X_{D-1}$, $a=a_1$. Then $b=mK+a$ and $X_1=u_1$ when the second digit exists. At widths one and two the outer digits give $K=2$ and $a=0$. At width three, putting $e=u_1$ and $y=y_1$, one gets $y+2=be+K$ and $y+2ba=2me$. Since $b\ge m+a$, one must have $a=0$ and then $K=2$.

At width four let $H=X_2$, $c=a_2$ and $f=u_2$. The two inner output digits give $y+f=be+H$ and $y+2=bf+K$, forcing $e=f$. Also $y+b(a+c)=m(e+H)+c$. For $e=0$ we have $H=K-2$, so the right side is less than $b$, forcing $a=c=0$. For $e=1$ we have $H=K-1$. Here $a=0$ already implies $c=0$ by following the inner carries, and $a>0$ contradicts the same equation. Both cases give $K=2$. Thus $b=2m$ through width four, so the [input is palindromic](pal-shift.md).

## Five digits and the largest possible base

Write the input as $[1,e,H,J,K-1]_b$, the earlier carry codes as $(0,a,c,d,0)$ and the last bits as $(1,e,f,g,1)$. With $y=y_1$ and $z=y_2$ the equations are

```math
\begin{aligned}
y+f&=be+H,&y+2&=bg+K,\\
y+b(a+d)&=m(e+J)+c,& z+g&=bf+J,\\
z+2bc&=2mH+2d.
\end{aligned}
```

The first line forces $e=g$ and $H+2=K+f$ except for the wrap $K=1$, $e=f=0$, $g=1$, $H=b-1$. That wrap forces $c=m-1$, $J+1=2(a+d+1)$ and $b=2m$, contradicting $K=1$. In the regular case $mH+d<b$ forces $c=0$. Equal incoming bits give $d=a$, hence $J=(2-f)(b-2m)+e$ and $K\ge2$.

Eliminating the digits leaves an integer $N>0$ satisfying

```math
N=(2-f)m-e-2a,\qquad (mN-1)(K-2)=(4m-N)a .
```

When $f=0$, the bound $J<b$ gives $K\le3$. When $f=1$ and $N\ge2$, we have $2a\le m-2$ and $K-2\le2a$. At $N=1$ in this last branch, $(m-1)(4m-2K-1)=3$ gives only $(m,b)=(2,4),(4,29)$. In all cases $2a<m$. The first addition produces a palindrome. More generally step $i$ with $1\le i<p$ is palindromic exactly when bit $p-1-i$ of $a$ is zero, numbering from zero at the least significant end. All other earlier codes are zero or equal to $a$.

For $p=2$ this rules out a nonpalindromic start. For $p=3$ the maximum base is 29, attained by $[1,1,6,22,6]_{29}$. For every $p\ge3$ the following family works and attains the maximum for $p\ge4$.

```math
b=m^2+m/2-1,\qquad x=[1,0,m-1,b-2m,m-1]_b .
```

Step one gives $[m,b-2m,2m-2,b-2m,m]_b$. For $2\le i<p$ put $u=2^{i-2}$ and $Z=(2m+1)u$. The word is $[Z,b+2u-2Z,2Z-4u-1,b+2u-2Z,Z-1]_b$. At $u=m/4$ the next addition gives $bx$.

## The six-digit equality case

Use $[1,e,H,J,R,K-1]_b$. The central pair has equal outgoing codes, so the earlier codes are $(0,a,c,c,w,0)$ and the last bits are $(1,e,f,f,h,1)$. With $y=y_1$ and $z=y_2$ the constraints reduce to

```math
\begin{aligned}
y+f&=be+H,&y+2&=bh+K,\\
y+b(a+w)&=m(e+R)+c,&z+h&=bf+R,\\
z+2bc&=m(H+J)+c+w,& J+h&=R+f.
\end{aligned}
```

For $K\ge2$ the first line gives $e=h$ and $H+2=K+f$. In the second pair the low incoming code is zero. If the outputs diverge, its final sum must equal $b-1$ or be at least $2b-m$. This follows by induction on the additions, since divergence requires a sum of $b-1$, which can persist or jump to $2b-2$. Neither range contains $be+K-2$, so $a=w$. Eliminating $H,J,y,z$ now gives

```math
R=(1+e-f)(b-2m)+K-2+e+2b(a-c).
```

If $a>c$ this exceeds the digit range. If $a<c$, nonnegativity requires $e=1$, $f=0$ and $K\ge4m+R+1$. Then $y\ge b$ contradicts $y+b(a+w)=m(e+R)+c$. Hence $a=c=w$. The same equation with $R<b$ gives $2a<m$, so the first addition produces a palindrome.

For $K=1$ we have $h=1$, $y=b-1$, $b=m+a$. The branch $e=f=1$, $H=0$ gives $a+w=2c+1$ and then $a(2c+2)=c+1$, impossible. The branch $e=f=0$, $H=b-1$ gives $b+w=2c+1$, $R=2a+w$ and $(2a-1)(a+w+1-m)=0$. Thus $R=b-1$ and $J=b-2$. The second pair starts and ends at $b-1$ with no low incoming carry. It must stay there, forcing $a=m-1$.

Conversely the [Mersenne shift](mersenne-shifts.md) realizes this word. Its second column carries at every earlier addition. An intermediate palindrome would force the entire carry row to vanish, which proves avoidance.

Lean sources cover [widths through four](../formal/SmallShift.lean), the [five-digit family](../formal/FiveFamily.lean), [equations](../formal/FiveColumns.lean), [reduction](../formal/FiveBalance.lean), [maximum](../formal/FiveMaximum.lean), [visit times](../formal/FiveTimes.lean), and the six-digit [columns](../formal/SixColumns.lean), [nonzero](../formal/SixNormal.lean) and [zero](../formal/SixZero.lean) units cases and [equivalence](../formal/SixMinimum.lean). The [census](carry-census.md) includes replay instructions.
