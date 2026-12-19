# Arithmetic obstructions and stable graph regimes for exact core returns

This note studies the exact two-core-map return

$$
F_{b,\ell+1}(F_{b,\ell}(w))=(b-1)b^{\ell+1}+bw,             \tag{1}
$$

with both core maps defined at their stated fixed widths. It proves the
universal necessary base condition

$$
\boxed{b\equiv2\ \text{or}\ 6\pmod{12}.}                   \tag{2}
$$

The proof gives the complete symbolic graph in every odd base and every
base divisible by four other than the small exceptional graph at base
four. These classes never admit (1). In particular, the infinite outer
family $b_m=3\cdot2^{2m-1}-4$ cannot have this exact return for $m\ge2$.

Condition (2) is **not sufficient**. A bounded survey of bases 2 through
150, exhausting all core widths at each base, finds returns exactly in
bases 2, 18, 26, 50, 98, and 146. The complete arithmetic classification
of the remaining $b\equiv2\pmod4$ class is not established here, nor is
an infinite family of accepting bases. Longer normalized periods remain
a separate question. No novelty claim is made.

## 1. Two universal modular constraints

Write $R_j$ for fixed-width reversal. The four intermediate quantities are

$$
\begin{aligned}
z&=w+bR_\ell(w)+(b-1)-b^\ell,\\
f&=z+R_{\ell+1}(z)+1,\\
y&=f+bR_{\ell+1}(f)+(b-1)-b^{\ell+1},\\
g&=y+R_{\ell+2}(y)+1.
\end{aligned}                                                \tag{3}
$$

Modulo $b-1$, every fixed-width reversal equals its input and every
power of $b$ equals one. Therefore

$$
z\equiv2w-1,\quad f\equiv4w-1,\quad
y\equiv8w-3,\quad g\equiv16w-5\pmod{b-1}.
$$

The target in (1) is congruent to $w$, giving

$$
\boxed{15w\equiv5\pmod{b-1}.}                              \tag{4}
$$

If $3\mid b-1$, this is impossible. Thus $b\not\equiv1\pmod3$.
This also excludes base four without having to analyze its exceptional
twelve-state graph.

Modulo $b+1$, fixed-width reversal satisfies
$R_j(x)\equiv(-1)^{j-1}x$. If $\ell$ is even, (3) gives
$f\equiv4w-5$ and $g\equiv1$, while the target is $2-w$.
If $\ell$ is odd, it gives $f\equiv1$ and $g\equiv-1$, while the
target is $-2-w$. Consequently every core also obeys

$$
\boxed{w\equiv(-1)^\ell\pmod{b+1}.}                       \tag{5}
$$

Leading zeros in the core do not invalidate either calculation: the
width in the reversal remains fixed throughout.

## 2. Four initial states in every base

Use the folded-state convention from
[the core-return automaton](core-return-automaton.md):

$$
(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R).
$$

Here $p$ is the previous low core digit and $t$ is the previous high
digit of $f$. All other coordinates are binary carries. Put
$s=\lfloor(b-1)/2\rfloor$. Initialization always produces exactly
these four states:

$$
\begin{aligned}
Z={}&(0,b-1,0,1,1,0,0,1,1,0),\\
P={}&(\lfloor(b+1)/2\rfloor,b-1,1,1-(b\bmod2),1,0,0,1,1,0),\\
Q_\delta={}&(\lfloor s/2\rfloor+1,s+\delta,
              1,s\bmod2,0,\delta,1,(b-1)\bmod2,1,0),
              \quad\delta\in\{0,1\}.
\end{aligned}                                                \tag{6}
$$

To derive this list, let $x=w_0$, and let $v=z_0+z_\ell$.
The top width condition on $f$ forces $v\le b-1$.

- If $v=b-1$, then $f_0=0$, $f_\ell=b-1$, and the $y$ end digits
  are $b-1,0$. The input digit is either $x=0$ or the unique solution
  of $2x+c_R=b+1$, giving $Z$ and $P$.
- If $v\le b-2$, then $f_0=v+1$, and the two $y$ end digits are
  $v,v+e_R$. Their required sum is $b-1$, so
  $v=s$, $e_R=(b-1)\bmod2$. Solving $2x+c_R-2=s$ gives $Q_0,Q_1$.

The zero state has a useful universal interpretation. Its outgoing
edges are **exactly** the four initial states (6), with high core digit
$b-1$ and low digit equal to the first coordinate of the target.
Indeed, the last two inward equations force the next $h$ pair to be
$(1,0)$ and the high digit to be $b-1$; all remaining equations then
become the initialization equations themselves. None of these edges
can be an even-center acceptance, since its new $h$ carries differ.
Nor is $Z$ an odd-center acceptance, since $c_L\ne c_R$.

Thus this branch merely permits another pair of outer core digits;
it cannot supply acceptance on its own.

## 3. All odd bases have the same four-state rejecting graph

Let $b=2h+1$, $h\ge1$. The three nonzero initial states have no outgoing
edge. The following argument proves this directly from the digit bounds.
For any of these states $h_L=1,h_R=0$ and $1\le p<b$, so a legal
inward edge must have $h'_L=0$. Its required $y$-digit sum is

$$
y_L+y_R=p-1.                                                \tag{7}
$$

### 3.1. The quarter states are dead

For $Q_\delta$, $p=\lfloor h/2\rfloor+1\le h$, $t=h+\delta$,
and $e_R=0$. The high $y$ digit is

$$
y_R=f_L+t+e'_R\ge h.
$$

This contradicts the sum $p-1\le h-1$ in (7).

### 3.2. The half state is dead

For $P$, the relevant fields are
$p=h+1,t=b-1,c_L=1,c_R=0,d_L=1,d_R=0,e_L=0,e_R=1$.
Write $f=f_L$. If $f=0$, the $y$ pair is $(b-1,0)$, too large for
the required sum $h$. Otherwise $f\ge1$, and the digit bounds force

$$
y_L=f-1,\quad y_R=f-1+e'_R,\quad
2f-2+e'_R=h.
$$

In particular, $f\le h$. The top $f$ digit and $d_R=0$ force
$d'_L=0$, so $z_L+z_R=f-1\le h-1$.

Let $x$ and $\bar x$ be the new low and high core digits. Here
$\bar x=h+h'_R\ge h$. With $u=x+\bar x\ge h$, the $z$ pair is

$$
z_L=u+1-bc'_L,\qquad z_R=u+c'_R.
$$

If $c'_L=0$, its sum is at least $2h+1$. If $c'_L=1$, the digit
bounds force $u=b-1,c'_R=0$, and its sum is $b-1=2h$. Both contradict
$z_L+z_R\le h-1$.

### 3.3. No accepting center remains

State $P$ has unequal $c$ carries. For $Q_\delta$, the proposed
central $y$ digit is $2t+1\ge b$, outside the digit range. Thus none
is an odd-center acceptance. They have no outgoing edge, and the only
edges from $Z$ fail even-center acceptance as proved above.

The complete reachable graph therefore has four states and four edges,
all four edges starting at $Z$. This proves that **no odd base** admits
(1), at any width.

## 4. Bases divisible by four have an eight-state rejecting graph

Let $b=4m$ with $m\ge2$. The initial states are

$$
\begin{aligned}
Z&=(0,4m-1,0,1,1,0,0,1,1,0),\\
P&=(2m,4m-1,1,1,1,0,0,1,1,0),\\
Q_\delta&=(m,2m-1+\delta,1,1,0,\delta,1,1,1,0).
\end{aligned}                                                \tag{8}
$$

Both $Q$ states are dead. The half state has exactly four successors

$$
\begin{aligned}
R_{\eta,\delta}={}&(\lfloor5m/2\rfloor-\eta,m-1+\delta,
                 1,m\bmod2,0,\delta,1,1,0,\eta),\\
&\eta,\delta\in\{0,1\},
\end{aligned}                                                \tag{9}
$$

all of which are dead. This makes the graph independent of the size of
$m$, apart from the displayed digit formulas and one parity bit.

### 4.1. Why the quarter states have no edges

At $Q_\delta$, the new $h'_L$ must be zero, the high core digit is
$\bar x=m-1+h'_R\le m$, and the required $y$ sum is $m-1$.
Because $e_L=e_R=1$, legality of $y_R$ forces $e'_L=1$. Writing
$f=f_L$, the sum equation becomes

$$
2f=5m-2\delta-e'_R.                                        \tag{10}
$$

Parity fixes $e'_R=m\bmod2$, and $1\le f\le b-2$.
The top $f$ digit is
$f_R=f+bd'_L+d'_R-b\delta$; its digit range consequently forces
$d'_L=\delta$. Hence

$$
z_L+z_R=f+b\delta.
$$

On the other hand, $c_L=c_R=1$ and legality of $z_R$ force $c'_L=1$.
Since $x\le b-1$ and $\bar x\le m$,

$$
z_L+z_R=2x+2\bar x+1+c'_R-2b\le2m.
$$

For $\delta=1$ the required sum exceeds $b$; for $\delta=0$, (10)
gives $f=(5m-(m\bmod2))/2>2m$. Both are impossible.

### 4.2. All four successors of the half state

At $P$, the required $y$ sum is $2m-1$ and
$\bar x=2m-1+h'_R$. The case $f_L=0$ would give a sum $b-1$ and
is impossible. Otherwise the $y$ equations give

$$
f_L=m,\qquad e'_L=e'_R=1.
$$

The $f$ equations then force $d'_L=0$ and $z_L+z_R=m-1$.
The $z$ equations force $c'_L=1$ and

$$
2x=5m-2h'_R-c'_R.
$$

Thus $c'_R=m\bmod2$, $x=\lfloor5m/2\rfloor-h'_R$,
and $f_R=m-1+d'_R$, giving exactly (9).
Every one of these four choices is legal. For example, its $z$ digits
are $\lfloor m/2\rfloor$ and $\lceil m/2\rceil-1$, and its $y$
digits are $m-1,m$, all in range.

### 4.3. All new states are dead

At $R_{\eta,\delta}$, put $p=\lfloor5m/2\rfloor-\eta$ and
$t=m-1+\delta\le m$. Since $1\le p$ and $p+1<b$, the high core
digit constraint forces $h'_L=\eta$. The required $y$ sum is

$$
p+b\eta.
$$

Again $e_L=e_R=1$ forces $e'_L=1$ on any legal edge. Using
$f_L\le b-1$ and $t\le m$ then bounds that same sum by

$$
y_L+y_R=2f_L+2t+1+e'_R-2b\le2m.
$$

For $\eta=0$, $p=\lfloor5m/2\rfloor\ge2m+1$, a contradiction.
For $\eta=1$, the extra $b$ already makes the required sum too large.
Thus all four states have no outgoing edges.

### 4.4. Center acceptance is impossible

At $Z$, the $c$ carries differ; at $P$, the $d$ carries differ.
At $Q_\delta$, an equal $d$ pair requires $\delta=0$, and then its
central $y$ value is $-1$. At every $R$ state that value is
$2t+1-b\le1-2m<0$. There is no odd-center acceptance.

An edge from $Z$ has unequal new $h$ carries. On an edge from $P$,
equal new $h$ carries require $\eta=0$, but then its low digit
$\lfloor5m/2\rfloor$ exceeds its high digit $2m-1$. Hence no edge
can be an even-center acceptance.

The graph consists of eight states and eight edges: four edges from
$Z$ to the initial states, and four from $P$ to (9). It has no accepting
path at any width. Base four, omitted by the hypothesis $m\ge2$, was
already excluded by (4). Thus **every base divisible by four is
excluded**. Combining this with the odd-base argument and (4) proves (2).

## 5. Consequence for the infinite outer-shell family

The outer arithmetic theorem constructs shells in every base

$$
b_m=3\cdot2^{2m-1}-4,\qquad m\ge1.
$$

For $m\ge2$, these bases are divisible by four. Section 4 therefore
rules out the exact return (1) in every one of them, at every core
width. The earlier tests at bases 20, 92, 380, and 1532 are instances of
this universal obstruction, rather than isolated unsuccessful searches.
The exception $m=1$ is base two, where returning cores do exist.

This does not exclude a longer normalized core cycle in these bases.
The proof above analyzes the four coupled equations (3) for precisely
two applications of $F$; a longer cycle has more intermediate equations
and a different folded graph. Extending the argument to all periods
would require a further invariant or obstruction.

## 6. A bounded survey of the remaining graph regimes

The script
[`scripts/probe_core_base_arithmetic.py`](../scripts/probe_core_base_arithmetic.py)
enumerates inward edges by solving their eight carry bits. For fixed
source state and carry assignment, eliminating the digit sums gives

$$
\begin{aligned}
S&=p-h_L+bh'_L,\qquad \bar x=S+h'_R-bh_R,\\
4x={}&S-2\bigl(2\bar x+c_L+c'_R-b(c'_L+c_R)
                  +d_L-bd'_L+t\bigr)\\
     &-e_L-e'_R+b(e'_L+e_R).
\end{aligned}                                                \tag{11}
$$

Thus there are at most 256 carry assignments to check per state,
independently of the size of the base. Every proposed quotient is
checked for integrality and against every original digit bound. This
uses the independently implemented edge solver from the existing
automaton validation script.

The survey covers bases 2 through 150, with **no core-width cutoff**.
The positive bases and minimum widths are:

| Base | Minimum core width | One shortest core, digits most significant first |
| --- | --- | --- |
| 2 | 2 | `[0, 1]` |
| 18 | 18 | `[4, 10, 14, 13, 17, 7, 13, 4, 14, 14, 4, 13, 8, 0, 14, 13, 9, 5]` |
| 26 | 3 | `[6, 14, 7]` |
| 50 | 7 | `[13, 2, 20, 12, 20, 2, 13]` |
| 98 | 14 | `[24, 6, 63, 30, 5, 58, 41, 40, 57, 6, 30, 62, 6, 25]` |
| 146 | 5 | `[36, 10, 92, 9, 37]` |

The script reconstructs a shortest path and verifies both core maps
directly with integer fixed-width reversals. Every intermediate width
bound is checked, along with (4) and (5). The result artifact retains
both intermediate central words and both image words for each witness.

Bases 50, 98, and 146 also pass the separate outer arithmetic criterion,
with minimum outer widths 36, 37, and 80. A full infinite-trajectory
certificate additionally needs the shell equations and nonpalindrome
witnesses; the present artifact proves their exact core returns only.
Those remaining obligations have since been completed in
[the extended-base shell proof](extended-base-shell-families.md), giving
explicit Lychrel families in all three bases for every shell k>=1.

Several bases satisfying (2), such as 6, 14, 38, and 58, have no return
at any width. The remaining graphs vary substantially: base 98 has
18,732 states, while base 146 has 588. All positive bases in this finite
survey happen to be $2\pmod8$, but no universal modulus-eight
obstruction is asserted here.

The later [symbolic all-base width classification](parametric-core-base-classification.md)
finds a width-seven core in base 1286, which is six modulo eight. This
explicit counterexample closes the stronger modulus-eight hypothesis.

## 7. Reproduction and limits

Run

```bash
python3 scripts/probe_core_base_arithmetic.py
```

The saved result is
[`results/core_base_arithmetic_bases2_150.json`](../results/core_base_arithmetic_bases2_150.json).
The script checks all 110 odd or divisible-by-four small-graph instances
in the range against the symbolic formulas above, including every edge.
It also compares state counts, edge counts, accepting counts, and
minimum widths with all 35 previously saved full graphs through base 36.

The universal result is (2), together with the explicit four-state and
eight-state classifications. The list of successful bases is a complete
all-width result **within the surveyed base range**, not a classification
of all bases. An arithmetic description of the remaining graph dynamics,
an infinite accepting-base family, and obstructions for arbitrary
normalized return periods are still open tasks in this investigation.
