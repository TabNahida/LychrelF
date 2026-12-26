# What repeated carry paths can and cannot do across bases

**English** · [简体中文](core-base-carry-pumping.zh-CN.md) · [Topic index](topics.md)

The [symbolic base classification](parametric-core-base-classification.md)
proved that a fixed accepting carry path determines at most one base.
This note uses that rigidity to examine width growth by repeating a
carry pattern. It does not increase the breadth-first width bound.

There are two distinct notions of a loop: returning to an actual complete
numeric state, and returning only to the same eight carry bits. They have
different consequences for changing the base.

## 1. Pumping an actual state loop fixes the base

Suppose a path at base $b_0$ consists of a prefix, a closed loop, and
an accepting suffix. The loop returns to the same complete folded state,
including both digit coordinates. Its insertion point precedes the final
even-center edge, if that is the chosen center parity.

For every $n\ge0$, repeat the loop $n$ times. Every repeated edge is valid
at $b_0$, and the fixed suffix still accepts. Thus each resulting fixed
carry word has an accepted core at $b_0$. The one-base-per-carry-path
theorem says that this same word cannot also accept at another base.

Therefore this construction produces **only the original base**, however
many times the loop is repeated. It can yield useful infinite core
languages within that base, as the base-26 loops already do. It cannot
produce an infinite sequence of different accepting bases.

The complete state condition is essential. A loop in the graph of carry
bits alone may change the two digit coordinates, so the preceding proof
does not apply to it. Such a loop needs a fresh symbolic calculation.

## 2. A finite catalogue of carry-only loops

The experiment starts with the 65 retained symbolic accepting paths in
the width-eleven artifact. Forgetting the two digit coordinates gives
a graph with 52 carry-bit vertices and 67 directed edges. Exhaustive
simple-cycle enumeration gives exactly six cycles:

```text
00001011
00001100
00001101 -> 00011110 -> 00111001 -> 00100110 -> 00001101
00011100 -> 00111101 -> 00101110 -> 00011100
01100011 -> 11010010 -> 11100000 -> 10010001 -> 01100011
01100110
```

Bits are ordered $`(c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)`$.
Each cycle is rotated to any matching insertion state on each saved path.
An even accepting edge is kept in the fixed suffix. Identical
prefix/loop/suffix/carry-parity templates are merged. This gives 129
controlled pumping templates, with no claim to cover all possible carry
cycles or all larger-width constructions.

Each fixed carry edge is evaluated with rational affine digits and the
exact interval/progression domain from the symbolic base classifier.
Two stopping rules provide statements about all later repetitions:

- if the repeated prefix becomes infeasible, every longer repetition
  contains that same failed prefix and is also impossible;
- if its base domain has a finite upper bound, every later repetition
  remains confined to that finite set of bases.

The initial computational budget was 32 repetitions per unresolved
template. It produced the following results:

| Initial outcome | Templates |
| --- | ---: |
| Actual complete-state loop: base fixed by Section 1 | 80 |
| A repeated prefix becomes infeasible | 38 |
| The fixed prefix already has a finite base domain | 3 |
| Still feasible within the repetition budget | 8 |

For the 38 failures, fifteen fail on the first repetition, ten on the
second, and thirteen on the fourth. These are exact failed-domain
certificates, so the corresponding larger repetition counts are excluded
as well. All eight budget-limited cases reduce to the same carry self-loop
with three possible suffixes. Section 4 resolves them analytically.

The initial bounded output is preserved in
[core_carry_pumping_initial_probe.json](../results/core_carry_pumping_initial_probe.json).
It is retained to distinguish the finite observation from the proof that
subsequently resolved it.

## 3. The tempting base-1286 continuation fails exactly

The base-1286 prefix ends at carry bits `00001101`, so the length-four
cycle through that vertex is a natural candidate for another width
parameter. Keep the base free; the original prefix is feasible on
$b\equiv6\pmod{256}$, $b\ge262$.

The first three added edges give the following states and exact domains:

| Next carry bits | New $p$ | New $t$ | Feasible bases |
| --- | --- | --- | --- |
| `00011110` | $(17b-1382)/1024$ | $(437b-318)/512$ | $b\equiv262\pmod{1024}$, $b\ge262$ |
| `00111001` | $(2297b+3370)/4096$ | $(317b-110)/2048$ | $b\equiv1286\pmod{4096}$, $b\ge1286$ |
| `00100110` | $(4129b-26054)/16384$ | $(5125b-12574)/8192$ | $b\equiv9478\pmod{16384}$, $b\ge9478$ |

The fourth edge, back to `00001101`, requires the low digit

```math
x=\frac{-119b+62922}{65536}. \qquad\text{(1)}
```

Its integrality refines the base domain to
$b\equiv25862\pmod{65536}$, $b\ge25862$. But $x\ge0$ requires
$b\le\lfloor62922/119\rfloor=528$. The domain is empty.
Thus one complete added loop already fails, and every positive number
of repetitions fails. This particular width extension cannot generate
more bases from the base-1286 symbolic prefix.

## 4. A quadratic invariant resolves the eight remaining templates

After removing initial zero-state padding, all eight start with the
carry path `10001110 -> 00001100`. At its final state,

```math
p_0=\frac{b-2}{16},\qquad t_0=\frac{5b-2}{8},\qquad
b\equiv2\pmod{16},\quad b\ge2. \qquad\text{(2)}
```

Repeat the carry self-loop `00001100`. Write $c=b-1$. Its exact
digit-coordinate map is

```math
p'=\frac{2c-3p-2t}{4},\qquad t'=c+\frac p2-t. \qquad\text{(3)}
```

Its fixed point is $(2c/15,8c/15)$. With
$u=p-2c/15$, $v=t-8c/15$, equation (3) becomes

```math
\binom{u'}{v'}=
\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}
\binom uv.
```

The positive definite form $Q(u,v)=4u^2-2uv+4v^2$ is preserved.
At the initial state (2), direct substitution gives

```math
\boxed{Q(u,v)=\frac{8c^2+45c+75}{120}.} \qquad\text{(4)}
```

Unlike a claim about the entire carry graph, this is a genuine invariant
for this specified fixed-carry self-loop. The three fixed suffixes produce
the following necessary center equalities at the loop's exit state:

| Suffix after the repeated loop | Center | Necessary equality |
| --- | --- | --- |
| `00001100` | Even | $7p+2t=2c$ |
| `00011100,00111101` | Odd | $-61p+34t=34c$ |
| `00011100,00111101,00101110,00011100` | Even | $-223p+502t=502c$ |

These are obtained by applying the stated carry equations to the suffix
and then imposing the exact center equality. Discarding the other digit
and carry restrictions only enlarges the candidate set, so each necessary
bound below is sufficient for an exclusion.

For an explicit intermediate calculation, keep $p,t,c$ as free input
coordinates at carry state `00001100`. Use equation (8) of the
[symbolic base classification](parametric-core-base-classification.md),
with its carry-dependent constants $K,J,C,D$, and substitute $b=c+1$.
The one-edge self-loop has the coordinates in (3). Its high digit is
$p$, so the even-center zero expression is
$p'-p=(-7p-2t+2c)/4$.

The longer suffixes share the following first two steps; the four-edge
suffix continues through the remaining two:

| Step | New carry bits | New first coordinate | New second coordinate |
| ---: | --- | --- | --- |
| 1 | `00011100` | $(-3p-2t+2c)/4$ | $(p-2t+2c+2)/2$ |
| 2 | `00111101` | $(5p+14t+2c-16)/16$ | $(-7p+6t+2c)/8$ |
| 3 | `00101110` | $(13p-66t+66c+64)/64$ | $(33p-10t+42c-32)/32$ |
| 4 | `00011100` | $(-171p+238t-238c)/256$ | $(-119p-26t+26c+128)/128$ |

Denote these coordinates by $`p_j,t_j`$. At step two the odd-center
expression is $`4t_2-p_2-3c-1=(-61p+34t-34c)/16`$. The high digit
of step four is $(13p-66t+66c)/64$, so subtracting it from $p_4$
gives $(-223p+502t-502c)/256$. Setting these expressions to zero
gives the displayed necessary equalities. These calculations use the
coordinate recurrence directly; the experiment's edge generator instead
eliminates the intermediate digit variables.

### 4.1. The one-edge even suffix: a finite divisor equation

The first equality becomes $7u+2v=0$, hence $Q=60u^2$.
Set $K=15p-2c$, an integer. Equation (4) then gives

```math
32K^2=8c^2+45c+75,
```

or, after completing a square,

```math
\boxed{(32K)^2-(16c+45)^2=375.} \qquad\text{(5)}
```

Put $`Y=16c+45=16b+29>0`$. The two positive integers
$`|32K|-Y`$ and $`|32K|+Y`$ multiply to 375. Their difference $2Y$ is
at most $375-1=374$, so $Y\le187$ and $b\le9$.
The progression in (2) then leaves only $b=2$.

### 4.2. The two-edge odd suffix: a norm bound

The second equality becomes $-61u+34v=24c$. The inverse matrix of
$Q$ is $`\frac1{15}\begin{pmatrix}4&1\\1&4\end{pmatrix}`$,
so Cauchy--Schwarz in this quadratic form gives

```math
(-61u+34v)^2\le1024Q(u,v).
```

Using (4) and dividing by 512 yields

```math
119c^2-90c-150\le0. \qquad\text{(6)}
```

At $c=2$ the left side is positive and it is strictly increasing for
$c\ge2$. Since $c$ is a positive integer, only $c=1$, or $b=2$,
can remain.

### 4.3. The four-edge even suffix: another norm bound

The third equality becomes $-223u+502v=264c$. Its squared dual norm
is 65536, so

```math
(-223u+502v)^2\le65536Q(u,v).
```

Substitution and division by 512 give

```math
15311c^2-5760c-9600\le0. \qquad\text{(7)}
```

Again the expression is positive at $c=2$ and increases thereafter.
Only $b=2$ can remain.

### 4.4. The surviving base permits zero inserted repetitions only

At $b=2$, the state (2) has $(p,t)=(0,1)$. One self-loop takes it
to $(0,0)$. From there, the next self-loop and the first edge of either
longer suffix require the nonintegral low digit $1/2$.
Thus one inserted repetition prevents every suffix from accepting,
and two or more inserted repetitions already fail in the repeated prefix.
Only the original zero-repetition base-two paths survive.

Initial zero-state padding does not change these states or the base.
This proves the result for all eight templates, for every repetition
count, rather than extending their finite iteration budget.

## 5. Result, evidence, and scope

All 129 controlled templates are now resolved as possible methods of
producing infinitely many different accepting bases:

- 80 retain the original base by complete-state loop rigidity;
- 38 become infeasible after a specified finite repetition count;
- 3 remain confined to an already finite base interval;
- 8 allow only their original zero-repetition base-two path, by Section 4.

None yields an infinite sequence of different bases. This is a result
about the explicitly defined finite catalogue, not an all-width
nonexistence theorem for such sequences. Other carry patterns or a
different rule for growing the carry word remain possible.

The script [probe_core_carry_pumping.py](../scripts/probe_core_carry_pumping.py)
saves the source artifact's hash, all six carry cycles, every template,
all relevant affine traces and exact failed domains, actual closing states,
and the analytic classification of the final eight cases in
[core_carry_pumping.json](../results/core_carry_pumping.json).

```bash
python3 scripts/probe_core_carry_pumping.py
```

The independent checker
[validate_core_carry_pumping.py](../scripts/validate_core_carry_pumping.py)
reconstructs the three suffix center expressions from the coordinate
recurrence with free symbolic inputs. It verifies $Q$ preservation, its
initial value, both dual norms and exclusion polynomials, and the constant
375 in the finite divisor identity using exact rational arithmetic.
Across the 129 templates, it also compares 131 distinct symbolic
fixed-carry edge cases with the independent numeric carry solver in
571 sampled domain checks. These sampled comparisons audit the edge
implementation; the all-repetition conclusions rely on the stated proofs.
The [validation record](../results/core_carry_pumping_validation.json)
includes the reconstructed intermediate coordinates and center expressions.

```bash
python3 scripts/validate_core_carry_pumping.py
```

The earlier bounded stage can also be reproduced explicitly:

```bash
python3 scripts/probe_core_carry_pumping.py --skip-analytic \
  --max-repetitions 32 --output results/core_carry_pumping_initial_probe.json
```

No wider unrestricted symbolic breadth-first search was performed. The
important extension is the distinction between complete-state and
carry-only loops, together with the invariant that resolves the latter
self-loop for arbitrary repetition counts. No novelty claim is made.
