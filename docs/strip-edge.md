# The last two positions in the ternary extremal case

**English** · [简体中文](strip-edge.zh-CN.md) · [Topic index](topics.md)

This fills the boundary step of the [classification of extremal pairs](strip-shapes.md). Let $3\le u<v$ be odd and coprime, $w=uv$ and $m=w+u+v-3$. Work in base three. We show that both carry bits change between positions 0 and $w$.

The alphabet argument in [FareyLocal](../formal/FareyLocal.lean) needs just $u+v-2$ aligned pairs for every phase choice. Hence we may complement the output words and the carries so that $X,Y$ take values in $\lbrace0,1\rbrace$. At least one bit changes, since a closed state would give an infinite match. Suppose exactly one changes.

## 1. The possible adjacent zeros

On one parity the two copies have different $c_i$ and equal $d_i$. At such positions, if $X_i=0$, then both copies have $c_{i+1}=1$. If both copies also contain the next column, $X_{i+1}=1$ by the [isolated-zero argument](strip-parity.md). We must now handle a match one pair shorter than in that argument.

The relevant parity visits all residues of $X$ among the first $2u$ positions. The only problem occurs when $v=u+2$, leaving an overlap of $2u-1$ columns. If $i=2u-2$ and $X_i=X_{i+1}=0$, then the first copy gives $Y_{i+1}=0$. Reducing the index by $v$ yields $Y_{u-3}=0$ on the same parity, so $X_{u-3}=0$. This makes an earlier forbidden pair with $X_{u-2}=X_i$.

This leaves only $i=2u-1$, just outside the overlap. Consequently any occurrence of `00` in $X$ must start at $-1$ modulo $u$, and requires $v=u+2$. This is [FareyLane.adjacent](../formal/FareyLane.lean).

## 2. An even distance between consecutive zeros

Suppose that two successive zeros in $X$ have distance $g=2k$. Sampling the endpoints and every other digit between them gives $k+1$ digits of total $k-1$. If the digit just before the first zero or just after the second were one, an adjacent sample would consist of $k+1$ ones. Then every alignment on $Y$ would have sampled sum $k$, implying period $g+2<v$. See [noHighRun](../formal/FareyTernary.lean).

Both flanking digits must therefore be zero. The two adjacent pairs start at the same residue, so $g+1=u$ and the low word must be $0\ 1^{u-2}\ 0$. Its total over $w$ is $(u+2)(u-2)=u^2-4$. The high total is a multiple of $u$ differing by exactly one. Thus $u$ divides 3 or 5.

For $u=3$ and $u=5$ the low words are `010` and `01110`. Keep all digits of $Y$ and both initial carries free. Use the following three necessary constraints with $Y$ repeated at period $u+2$.

```math
Y_i+c_i=X_i+c_{i+2},\qquad c_i\le X_i+c_{i+1},\qquad c_i,Y_i\in\lbrace0,1\rbrace.
```

Already the first 11 and 29 instances respectively are inconsistent. [StripEnds](../formal/StripEnds.lean) proves both contradictions in integer arithmetic. This rules out the even distance.

## 3. Closing the argument

By the [transfer of odd distances](../formal/FareyTilt.lean), $Y$ also has only odd distances. Here even a hypothetical even distance in $Y$ would be at most $v-1$ since $v$ is odd. This is why the shorter aligned window still suffices. Both words have even period totals. That contradicts exactly one changed bit. [StripEdge](../formal/StripEdge.lean) proves the conclusion for all odd coprime periods in this range.
