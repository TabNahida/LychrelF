# Sharp endpoint growth bounds in every base

## 1. Result and scope

Let $b\ge2$, and let a closed reverse-and-add endpoint walk have $p$
steps and total digit-length growth $g$. Put

$$
L=1+\lfloor\log_2 b\rfloor.
$$

Then

$$
\boxed{\frac pL\le g\le U_b p,\qquad
U_b=\begin{cases}
1,&b=2,\\
2/3,&b=3,4,\\
1/2,&b\ge5.
\end{cases}}                                                     \tag{1}
$$

Both endpoints of this interval are attained by walks in the necessary
endpoint graph, in every base. Therefore no smaller interval can follow
from that graph alone. Tight walks are not automatically realizable by
complete digit families.

The bounds apply to every fixed-boundary return, regardless of its
interior word periods, number of growing regions, or boundary widths.
Here $g$ is the total increase in numeral length, not necessarily the
increase in a template's parameter. In particular, adding one copy to
each of two words of width $r$ gives length growth $2r$.

The same potentials give a further result for every infinite trajectory
starting at $n_0>0$ on which reverse-and-add continues, including after
any palindrome:

$$
\frac1L\le\liminf_{t\to\infty}\frac{\ell(n_t)}t
\le\limsup_{t\to\infty}\frac{\ell(n_t)}t\le U_b.                 \tag{2}
$$

This does not assert convergence, attainment by actual trajectories, or
avoidance of palindromes. It concerns digit growth alone.

## 2. Reduce the endpoint equations to their sum

For a numeral with at least two digits, write $x$ for its last digit,
$y$ for its first digit, and $h\in\{0,1\}$ for the carry entering the
leading column. Set $s=x+y$, so $1\le s\le2b-2$. The exact endpoint
transition is

$$
x'=s\bmod b,\quad \delta=\lfloor(s+h)/b\rfloor,\quad
y'=\begin{cases}s+h,&\delta=0,\\1,&\delta=1.\end{cases}
$$

Consequently the endpoint sum alone has the following transition:

$$
s'=\begin{cases}
2s+h,&\delta=0,\\
s-b+1,&s\ge b,\\
b,&s=b-1,\ h=1.
\end{cases}                                                       \tag{3}
$$

The last case is an exceptional overflow: the low addition has no carry,
but the high addition does. Omitting it would give an incorrect upper
bound in the small bases. Every actual endpoint edge obeys (3). Allowing
both values of $h$ independently only enlarges the set of possibilities.

For an edge cost $a\delta+c$ and potential $P$, the inequality

$$
a\delta+c+P(s)-P(s')\ge0                                        \tag{4}
$$

telescopes on any closed walk to $ag+cp\ge0$.

## 3. Uniform lower potential

Write $r=\lfloor\log_2 b\rfloor$, so $L=r+1$. Take

$$
P_L(s)=-\lfloor\log_2 s\rfloor.
$$

For a nonoverflow edge, (3) gives
$\lfloor\log_2(2s+h)\rfloor=1+\lfloor\log_2s\rfloor$.
Its reduced cost for $L\delta-1$ is exactly zero.

For an ordinary overflow, $s'=s-b+1$. We need

$$
\lfloor\log_2s\rfloor-\lfloor\log_2(s-b+1)\rfloor\le r.         \tag{5}
$$

If $s<2^{r+1}$, the first term is at most $r$ and the second is
nonnegative. Otherwise $s<2b\le2^{r+2}$, so the first term is $r+1$;
since $b\le2^{r+1}-1$ in this case, $s-b+1\ge2$, and the second term
is at least one. This proves (5). At the exceptional overflow, $s$ goes
from $b-1$ to $b$, so its logarithmic rank does not decrease at all.
Thus every edge satisfies

$$
L\delta-1+P_L(s)-P_L(s')\ge0.
$$

This proves the lower bound for every base, with no period cutoff.

### 3.1 A tight walk from the binary expansion of the base

Start at endpoints $(x,y)=(0,1)$, hence sum $s=1$. Read the remaining
$r$ binary digits of $b$, in order, as the carry choices $h$.
Each nonoverflow edge sends $s$ to $2s+h$, so after those $r$ edges
the sum is exactly $b$. Every proper binary prefix is at most $b/2$,
which makes these choices valid nonoverflow edges. An overflow with
$h=0$ then returns to $(0,1)$.

The resulting endpoint walk has $(p,g)=(L,1)$. The binary expansion is
a way of specifying the carry choices; it does not change the numeral's
base from $b$ to two.

## 4. Uniform upper potential

For $b\ge5$, define

$$
P_U(s)=\begin{cases}
\lfloor\log_2 s\rfloor,&s<b,\\
1+\lfloor\log_2(s-b+1)\rfloor,&s\ge b.
\end{cases}                                                       \tag{6}
$$

We prove $1-2\delta+P_U(s)-P_U(s')\ge0$.

If an edge has no overflow and its successor also lies below $b$,
the potential rises by exactly one. If its successor is at least $b$,
then $s+h\le b-1$, giving

$$
s'-b+1=2s+h-b+1\le s.
$$

Equation (6) therefore rises by at most one, as required. At an ordinary
overflow $s'=s-b+1\le b-1$, so the potential drops by exactly one.
Finally the exceptional edge is $b-1\to b$. Its potential drop is
$\lfloor\log_2(b-1)\rfloor-1\ge1$ precisely when $b\ge5$.
This proves $2g\le p$ in all these bases.

The two-edge endpoint walk

$$
(b-2,1)\xrightarrow{h=0,\delta=0}(b-1,b-1)
\xrightarrow{h=0,\delta=1}(b-2,1)
$$

attains equality. It is an endpoint witness, not a family certificate.

### 4.1 The exceptional small bases

For $b=3,4$, use edge cost $2-3\delta$ and the following potentials:

| Base | $P_U(1),P_U(2),\ldots,P_U(2b-2)$ |
| --- | --- |
| 3 | $-3,-1,-2,0$ |
| 4 | $-3,-1,-1,-2,0,0$ |

Direct substitution into the two choices in (3) gives nonnegative
reduced costs on every edge. Equality is attained by the carry words
$(0,1,0)$ at base three and $(1,1,0)$ at base four, both starting and
ending at $(0,1)$ with two overflows in three steps.

In base two, the bound $g\le p$ is immediate from $\delta\le1$.
The carry word $(1,0)$ gives two overflows and returns $(0,1)$ to itself.
Thus the exceptions in (1) are necessary, not an artifact of the proof.

## 5. Finite trajectories and asymptotic growth

For an arbitrary path of $t$ steps, let $G_t$ be its accumulated length
increase. Telescoping (4) leaves the bounded endpoint term
$P(s_0)-P(s_t)$ instead of zero. If $K=\lfloor\log_2(2b-2)\rfloor$,
the lower potential takes values in $[-K,0]$, so

$$
G_t\ge\frac{t-K}{L}.                                             \tag{7}
$$

For $b\ge5$, the upper potential takes values in $[0,K]$, giving

$$
G_t\le\frac{t+K}{2}.                                             \tag{8}
$$

In bases three and four its range has length three, giving
$G_t\le(2t+3)/3$; in base two, $G_t\le t$. These bounds apply from
any initial numeral with at least two digits. A positive one-digit
start eventually leaves that finite set because $T_b(n)>n$.
Dividing by $t$ and discarding the finite initial segment proves (2).
Finite experiments suggested the interval; these potentials establish
it at every time and in every base.

### 5.1 A one-run period bound growing with the base

Combine (1) with the earlier [digit-sum congruence](one-run-reverse-automaton.md).
In an even base, suppose the sole growing constant digit $d$ is coprime
to $b-1$. Its return requires

$$
\operatorname{ord}_{b-1}(2)\mid p,\qquad (b-1)\mid g.
$$

For $b\ge6$, $g\le p/2$ therefore forces $p\ge2(b-1)$. More precisely,
writing $o=\operatorname{ord}_{b-1}(2)$ gives

$$
p\ge o\left\lceil\frac{2(b-1)}o\right\rceil.                     \tag{9}
$$

For example, this bound is 18 in base ten, 36 in base fourteen, 40 in
base eighteen, 54 in base twenty, and 60 in base twenty-six. In base ten
it concerns bulk digits $1,2,4,5,7,8$; it does not apply to the separate
bulk orbit $3,6$. It also does not constrain the four-step two-run core
families. The base-four upper bound $2/3$ instead gives $p\ge6$, matching
the known one-run construction. These are necessary lower bounds, not
claims that the first permitted periods can close their boundaries.

## 6. A universal three-digit bulk cycle with impossible seven-step closure

Let $M=b-1$. The following seven paired radial states form a cycle in
the necessary width-three bulk graph, in every base $b\ge2$:

```text
(00M, 00M)
-> (10(M-1), (M-1)01)
-> (M0M, MM0)
-> (M00, 0M0)
-> (MM0, 0MM)
-> (0M0, 00M)
-> (0MM, M0M)
-> (00M, 00M).
```

Here each displayed item has three digits; parentheses around $M-1$
denote one digit. The first six edges have overflow one and the last
has overflow zero. Substitution into the periodic carry equations
checks each edge; the saved checker does so directly.

Its growth rate is $6/7$. In bases three and four this exceeds $2/3$;
in every larger base it exceeds $1/2$. In these bases neither a single
traversal nor any repeated traversal can have a finite boundary lift,
regardless of middle-word width. In base two, every endpoint edge
alternates the two states $A=(0,1)$ and $B=(1,1)$, so a seven-step closed
endpoint walk is impossible there as well. Total-period parity alone
would leave even repetitions open. The labels provide the missing step:
every nonoverflow edge must start at $A$, whereas repeated copies of
the word $1111110$ put successive nonoverflow edges seven steps apart.
An odd number of edges switches $A$ and $B$, so two such zero labels
cannot both occur. Thus no repeated traversal lifts in base two either.

This records an unsuccessful general construction explicitly: positive
growth in a necessary bulk graph can persist in every base while every
repeated traversal fails at the outer endpoints. It does not exclude
other width-three cycles, including slower ones.

## 7. Implementation and independent audit

The implementation is
[exterior_universal_bounds.py](../lychrelf/exterior_universal_bounds.py).
The [generator](../scripts/certify_universal_exterior_bounds.py) checks
both explicit potentials on all scalar edges in bases 2--256, plus
binary threshold cases in twelve large bases around $2^{10},2^{31},
2^{63},2^{127}$. It audits 138,780 scalar edges and the universal bulk
cycle in all 267 selected bases.

The [independent validator](../scripts/validate_universal_exterior_bounds.py)
imports no package implementation. It regenerates 174,720 full endpoint
edges in bases 2--64, then uses exact rational minimum-cycle-mean dynamic
programming to recover both sharp endpoints. It also replays all 3,038
recorded witness steps, including the very large bases. The two results
are [the explicit certificates](../results/universal_exterior_growth.json)
and [the independent audit](../results/universal_exterior_growth_validation.json).
The tests compare actual three-digit integer additions with the scalar
transition and both potential inequalities, and check large-base witnesses.

```bash
python3 scripts/certify_universal_exterior_bounds.py
python3 scripts/validate_universal_exterior_bounds.py
python3 -m unittest tests.test_exterior_universal_bounds -v
```

The universal proof is the algebra in Sections 2--5; enumerating these
finite bases is an implementation audit. No new Lychrel base or claim
about the decimal existence problem follows from a growth bound alone.
