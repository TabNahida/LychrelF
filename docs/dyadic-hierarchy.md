# A 2-adic carry-prefix hierarchy and a barrier to finite graph closure

**English** · [简体中文](dyadic-hierarchy.zh-CN.md) · [Topic index](topics.md)

## 1. Structural result

The [dyadic sieve](dyadic-core-base-sieve.md) proves nine complete
base-progression results. Some other progressions hit its finite graph
threshold. For a particular infinite chain of those progressions,
raising that threshold can never close the literal affine-state/domain
graph. The obstruction is an explicitly described carry-prefix hierarchy,
not a long finite computation.

Let beta be the unique 2-adic integer root of

```math
f(b)=8b^2+29b+38.\qquad\text{(1)}
```

Start at the symbolic state

```math
p_0=(b-2)/16,\qquad t_0=(5b-2)/8,
```

with carry word `00001100`, on `b=2 mod16`, `b>=2`. This state is
reached by the boundary prefix `10001110,00001100`. Repeat the
`00001100` self-loop n times. There is an explicitly computable finite
lower bound L_n such that the **exact** legal base domain is

```math
\boxed{\mathcal D_n=
\{b\ge L_n:b\equiv\beta\pmod{2^{2n+4}}\}.}\qquad\text{(2)}
```

Consequently every finite prefix has arbitrarily large legal integer
bases, but no positive integer base supports this loop indefinitely.
Every dyadic progression containing beta modulo its modulus has an
infinite reachable graph under the existing literal affine-state/domain
keys, even when all singleton states are evaluated exactly.

This is a structural limitation of that graph representation and its
closure strategy. It does not rule out a different finite abstraction,
an accelerated parametric transition, or an invariant proof. Nor does
it exclude all returning cores in these progressions: other carry
choices and center terminations remain available. No improvement of
the frozen global density bound `17/192` is claimed.

## 2. Exact loop arithmetic and the integrality hierarchy

Put `c=b-1`. The self-loop maps

```math
p'={-3p-2t+2c\over4},\qquad
t'={p-2t+2c\over2}.\qquad\text{(3)}
```

Its eight digits reduce to

```text
high=p, low=p', z_L=z_R=p+p', f_L=f_R=t', y_L=y_R=p/2.
```

Write

```math
p_n={P_nb+Q_n\over d_n},\qquad
t_n={R_nb+S_n\over d_n/2},\qquad d_n=4^{n+2}.
```

The exact integer recurrences are

```math
\begin{aligned}
P'&=-3P-4R+2d,&Q'&=-3Q-4S-2d,\\
R'&=P-4R+2d,&S'&=Q-4S-2d,&d'&=4d,
\end{aligned}\qquad\text{(4)}
```

starting from `(P,Q,R,S,d)=(1,-2,5,-2,16)`. In particular every P_n
is odd, so integrality of p_n specifies exactly one residue modulo d_n.

More directly, suppose the entire prefix through state n is integral.
Changing b by d_n changes p_n by the odd P_n and t_n by the even
integer `2R_n`. In the numerator of p' in (3), this changes the value
by `-3P_n-4R_n+2d_n`, which is odd. Exactly one of the four lifts of
the current base residue modulo `4d_n` therefore makes p' integral.
That congruence also forces p_n even; hence t' and p_n/2 are integral,
as are all the other displayed digits. This proves by induction that
the exact integrality domains are one nested residue class at each
modulus d_n, without discarding any base.

The first residues are

```text
n:        0, 1,   2,   3,    4,     5,     6,      7,      8
residue:  2, 2, 130, 386, 1410, 13698, 30082, 161154, 685442
modulus: 16,64, 256,1024, 4096, 16384, 65536, 262144,1048576.
```

The next sections prove both their all-index identification with beta
and the nonempty real digit domains in (2).

## 3. Identifying the unique 2-adic limit

The compatible residue classes define a 2-adic integer beta. For any
fixed n, substituting beta into p_n,t_n gives 2-adic integers because
the corresponding exact congruences hold. Center the affine map (3):

```math
z_n=\binom{p_n}{t_n}-(b-1)\binom{2/15}{8/15},\qquad
z_{n+1}=Az_n,\qquad
A={1\over4}\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}.
```

Let lambda be the odd 2-adic root of `lambda^2+7lambda+16=0`.
It exists uniquely by lifting the simple root one modulo two.
The row `ell=(2,lambda+3)` satisfies `ell A=(lambda/4)ell`.
Since lambda is odd, multiplication by lambda/4 reduces the 2-adic
valuation by two at every step. At b=beta, z_n is integral for all n
(the denominator 15 is odd), so

```math
\ell z_0=0.\qquad\text{(5)}
```

Otherwise the valuation of `ell z_n` would eventually become negative,
contradicting integrality. This step uses the full infinite family of
exact congruences, not a finite truncation of the residue list.

The initial centered coordinates are

```math
z_0=\binom{(-17b+2)/240}{(11b+34)/120}.
```

Thus (5) says

```math
(11\lambda+16)\beta+34\lambda+104=0.\qquad\text{(6)}
```

Eliminate lambda using its quadratic equation. The exact polynomial
calculation is

```math
\begin{aligned}
&(16b+104)^2-7(16b+104)(11b+34)+16(11b+34)^2\\
&\qquad\qquad=120(8b^2+29b+38).
\end{aligned}\qquad\text{(7)}
```

Equation (6) therefore gives f(beta)=0. Conversely, f has exactly one
root modulo every power of two: modulo two it is b, and its derivative
`16b+29` is always odd. Each root has exactly one lift to the next
power. Hence the integrality residues of Section 2 are exactly the
roots of f modulo d_n, proving the congruence part of (2).

There is no positive integer common to all these residue classes.
Such an integer would have f(b) divisible by every power of two, hence
f(b)=0, whereas all three coefficients of f are positive. This proves
that every fixed positive base eventually fails an integrality
condition on this repeated loop. No irrational-rotation heuristic or
assumed equidistribution is needed.

## 4. Every finite congruence class has an unbounded legal tail

Let a_n and d_n^* denote the coefficients of b in p_n and t_n; this
notation d_n^* is separate from the denominator d_n. Their affine map
has fixed point `(2/15,8/15)`. In centered slope coordinates `(u,v)`,

```math
Q(u,v)=4u^2-2uv+4v^2={1\over15}
```

is invariant. The matrix of Q is positive definite, with inverse
`(1/15)*[[4,1],[1,4]]`. Applying its dual norm to each required linear
functional gives

```math
0\le a_n\le4/15,\qquad
2/5\le d_n^*\le2/3,\qquad
1/5\le a_n+a_{n+1}\le1/3.\qquad\text{(8)}
```

The lower bound on a_n is actually strict. Its numerator P_n is odd
and its denominator is d_n, so it cannot be zero. Thus every digit
listed after (3) has slope strictly between zero and one. For any
fixed finite prefix, all its digit inequalities therefore hold once
b exceeds a finite threshold. They impose lower bounds only, not an
upper endpoint.

For an affine digit `a*b+k` with `0<a<1`, its exact lower threshold is

```math
b\ge\max\left(\left\lceil{-k\over a}\right\rceil,
                    \left\lceil{k+1\over1-a}\right\rceil\right).\qquad\text{(9)}
```

Taking the maximum of (9) over the finite prefix and b>=2, then
rounding upward to the integrality residue, gives the exact minimum
base L_n used in the certificate. No small exceptional bases are
silently dropped. For example b=2 permits one insertion but not two.

A useful additional identity explains the observed square numerators:

```math
P_n=q_n^2,\qquad q_0=1,\quad q_1=-3,\quad
q_{n+2}=q_{n+1}-4q_n.\qquad\text{(10)}
```

Both P_n and q_n^2 obey
`X_(n+3)=-3X_(n+2)+12X_(n+1)+64X_n`, as follows from their exact
three-dimensional operators. Their first three values are 1,9,49,
so they agree for all n. Every q_n is odd. This supplies an alternative
strict-positivity proof and is an identity of recurrences, not a fit.

## 5. Consequence for finite graph closure

Fix any dyadic cylinder `b=beta mod2^k`, with k>=2 and b>=2. For all
large enough n, the class in (2) lies inside that cylinder and contains
arbitrarily large bases. The actual boundary prefix and n loops are
therefore feasible on an infinite domain. They appear in its exact
reachable symbolic graph by the same path-coverage argument used in
the frozen sieve.

These states cannot merge under the existing representation. The
coefficient of b in p_n has odd numerator and reduced denominator
`2^(2n+4)`, so it differs at every depth. Their exact integrality-domain
moduli also increase without bound. All those domains are infinite,
so singleton evaluation never applies to this chain.

Accordingly no finite state threshold can close that literal graph.
For example the unique root cylinder modulo 256 is `b=130 mod256`,
one of the previously capped classes. This result does not assert
that every capped class has this cause. It proves that simply raising
caps cannot settle at least this entire nested chain of classes.

There is no contradiction between infinitely many feasible finite
prefixes across bases and failure at every fixed integer base. The
base is allowed to change with the prefix length. The limiting object
is a 2-adic root, not a positive integer base and not a Lychrel seed.

## 6. Experiments, discarded approaches, and limits

The initial inspection attempted to reuse closed-state patterns from
the nine finite sieve graphs. Along this loop, growing odd-numerator
dyadic coefficients instead rule out literal state repetition. A
finite-state quotient based solely on those existing keys therefore
cannot provide the desired induction on the root cylinders.

The discovery traced just this one chosen carry branch through twenty
repetitions; it did not increase a global graph cap or scan a finer
grid of base residues. The packaged controls extend the same explicit
recurrence to 64 repetitions to audit the formulas, with an independent
exact-domain replay and bounded numeric bases b<=4096. These limits
are transcription controls only. The real-norm argument, unique
congruence lifting, and 2-adic eigenfunctional prove the unbounded claims.

The [earlier center theorem](base27026-self-loop.md) already excludes
positive insertions when this loop is followed by its particular
base-27026 suffix. The present result concerns prefix feasibility and
the obstruction to uniform finite graph closure. It does not extend
that center theorem to arbitrary suffixes, classify all other paths,
or construct a new accepting family. A useful next step is an exact
accelerated treatment of such parametric chains with their exits.

## 7. Reproduction

```bash
python3 scripts/probe_dyadic_hierarchy.py
python3 scripts/validate_dyadic_hierarchy.py
```

All files are new. The independent validator uses the frozen separate
Fraction column solver for the 64 exact loop edges, not the new domain
formula. It also checks the quadratic norm and polynomial elimination,
the two operator identities behind (10), every saved Hensel residue,
and bounded integer-prefix controls. No prior certificate or actual
reverse-and-add trajectory is rewritten.
