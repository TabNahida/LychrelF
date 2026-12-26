# Exact stopping times and acceleration of the dyadic carry chain

**English** · [简体中文](dyadic-chain-acceleration.zh-CN.md) · [Topic index](topics.md)

The [2-adic hierarchy](dyadic-hierarchy.md) describes the boundary prefix
`10001110 -> 00001100`, followed by n repetitions of `00001100`.
Its previous exact domain included both a congruence and an explicitly
computed digit threshold. Here the threshold is proved redundant on
integer bases. This gives an exact stopping-time formula and a direct
jump to any legal state, without expanding the intervening graph.

Let `f(b)=8b^2+29b+38` and let beta be its unique 2-adic integer root.
For every n>=0, the exact legal domain is

```math
\boxed{b\ge2,\qquad b\equiv\beta\pmod{2^{2n+4}}.} \qquad\text{(1)}
```

For an integer base `b=2 mod16`, the maximum number of legal loop
repetitions is exactly

```math
\boxed{N(b)=\left\lfloor{v_2(f(b))-4\over2}\right\rfloor.} \qquad\text{(2)}
```

Other bases cannot enter this particular boundary prefix. Neither
formula rejects other carry choices or center terminations, and neither
constructs a returning core or an ordinary Lychrel number.

## 1. The full quadratic invariant removes all digit thresholds

Put c=b-1. The formal loop, even before integrality is imposed, is

```math
p'=(-3p-2t+2c)/4,\qquad t'=(p-2t+2c)/2.
```

Center at `(2c/15,8c/15)` and write the displacement as z. Then

```math
z'=Az,\quad A={1\over4}\begin{pmatrix}-3&-2\\2&-4\end{pmatrix},
\quad Q(z)=4z_1^2-2z_1z_2+4z_2^2.
```

Direct multiplication gives `A^T Q A=Q`. At the actual initial state
`p_0=(b-2)/16, t_0=(5b-2)/8`, the displacement is

```math
z_0={1\over240}(-17b+2,22b+68),\qquad
\boxed{Q(z_n)=Q(z_0)={f(b)\over120}.} \qquad\text{(3)}
```

The earlier hierarchy used the invariant only for slopes as b varies.
Equation (3) retains the constants too, giving bounds at every actual
base and every formal loop index. The inverse matrix of Q is
`(1/15)*[[4,1],[1,4]]`. Its dual norm yields

```math
\begin{aligned}
|p-2c/15|&\le\sqrt{f(b)/450},\\
|t-8c/15|&\le\sqrt{f(b)/450},\\
|p+p'-4c/15|&\le\sqrt{f(b)/1800}.
\end{aligned} \qquad\text{(4)}
```

For the last row the centered functional is `z_1/4-z_2/2`.
The following squared comparisons verify the required real bounds.
All expressions are exact polynomials, with no rounded square roots.

| Comparison | Squared margin |
| --- | --- |
| `sqrt(f/450) < 2c/15+1` | `(b+4)/6` |
| `sqrt(f/450) < c-2c/15` | `(22b^2-47b+20)/30` |
| `sqrt(f/450) <= 8c/15` | `(8b^2-19b+6)/30` |
| `sqrt(f/450) < b-8c/15` | `(6b^2+13b+6)/30` |
| `sqrt(f/1800) <= 4c/15` | `(8b^2-19b+6)/120` |
| `sqrt(f/1800) < c-4c/15` | `(64b^2-131b+62)/120` |

To check signs uniformly for b>=2, substitute `b=s+2`, s>=0. The
numerators with negative coefficients become respectively
`22s^2+41s+14`, `8s^2+13s`, and `64s^2+125s+56`.
All comparison right sides before squaring are nonnegative, and those
used for strict bounds are positive. Thus, at every formal state,

```math
-1<p<b-1,\qquad 0\le t<b,\qquad 0\le p+p'<b-1. \qquad\text{(5)}
```

The loop's complete digit list is

```text
high=p, low=p', z_left=z_right=p+p',
f_left=f_right=t', y_left=y_right=p/2.
```

If a source is integral and the new p' is integral, its numerator modulo
two forces p even. Consequently t', p/2, and every remaining digit are
integral too. Equation (5) applies to both consecutive states; an
integral p strictly greater than -1 is nonnegative. Every digit is
therefore in `[0,b-1]`. There is no extra digit inequality that can
reject an otherwise integral loop prefix.

The boundary transition itself is legal exactly for `b=2 mod16`, b>=2,
as established by its explicit columns in the
[independent hierarchy review](dyadic-hierarchy-review.md). The nested
integrality classes were already proved to be beta modulo `2^(2n+4)`.
Combining that result with (5) proves (1). In particular the exact
minimum legal base is the least nonnegative root residue r_n, which is
always `2 mod16` and hence at least two. The earlier threshold
calculation was correct; its additional bound never removes a positive
integer in the required congruence class.

## 2. A valuation computes the precise stopping point

The polynomial f has one root modulo every power of two. Membership
in (1) is therefore equivalent to `v_2(f(b))>=2n+4`. This proves (2).
The polynomial is strictly positive for b>=2, so its valuation is
finite. At the first failed loop, `-3p-2t+2(b-1)` is not divisible by
four; the accelerated terminal-state routine returns this explicit
integrality witness.

Examples are:

| Base | Maximum repetitions | Last p,t | Next low numerator modulo 4 |
| ---: | ---: | --- | ---: |
| 2 | 1 | 0,0 | 2 |
| 18 | 0 | 1,11 | 1 |
| 130 | 2 | 25,86 | 3 |
| 386 | 3 | 9,166 | 3 |
| 1410 | 4 | 375,818 | 1 |
| 52866 | 2 | 10119,35106 | 1 |
| 4073906 | 0 | 254619,2546191 | 3 |

For b>=2, `f(b)<=32b^2`, since their difference is
`(b-2)(24b+19)`. A legal n thus satisfies `4^n<=2b^2`.
In particular `N(b)<=bit_length(b)`. This is a quantitative bound for
one fixed branch, not a bound on the length of a general core path.

## 3. Jumping to an exact state

Let `M=[[-3,-2],[2,-4]]` and `s=4^n`. Then

```math
\binom{p_n}{t_n}
=\binom{2c/15}{8c/15}
 +{M^n\binom{-17b+2}{22b+68}\over240s}. \qquad\text{(6)}
```

Binary exponentiation evaluates M^n in `O(log(n+1))` integer matrix
products. This counts products, not bit operations: the output
coefficients themselves have O(n) bits, so no constant-size or
logarithmic-bit-cost claim is made.

If `M^n=[[a,h],[j,d]]`, the canonical coefficient tuple for
`p_n=(P_n*b+Q_n)/(16s)` and `t_n=(R_n*b+S_n)/(8s)` is

```math
\begin{aligned}
P_n&=(32s-17a+22h)/15,&Q_n&=(-32s+2a+68h)/15,\\
R_n&=(128s-17j+22d)/30,&S_n&=(-128s+2j+68d)/30.
\end{aligned} \qquad\text{(7)}
```

These quotients are integral because (6) is exactly the original
coefficient recurrence with its initial data. That recurrence also
proves P_n odd. Consequently

```math
r_n=-Q_n P_n^{-1}\pmod{16s} \qquad\text{(8)}
```

computes the unique legal residue directly, without successive Hensel
lifting. Formula (6) or (7), evaluated at a legal base, gives an exact
integer state. No states between zero and n need be stored.

## 4. Complete fixed-base exits with only two boundary checks

The independent [all-exit classification](dyadic-exits.md) proves that
every possible next carry word is `0 g 0 f 1 e 0 h`. At an integral
hierarchy state p,t, parity fixes

```math
e=1-(p\bmod2),\quad F=b-1-t+\lceil p/2\rceil,
\quad g=F\bmod2,\quad L_0=\lfloor F/2\rfloor-p.
```

The next state is `(L_0-h,F+f)`. The full quadratic invariant makes its
digit-domain test particularly simple:

```math
\boxed{h\in\{0,1\},\ h\le L_0;\qquad
f\in\{0,1\},\ f\le b-1-F.} \qquad\text{(9)}
```

All other digit constraints hold automatically, and `L_0>=0, 0<=F<b`.
Thus (9) generates every next edge, including cases where the original
self-loop is no longer legal. It does not discard non-loop exits.

Here is the additional bound needed to prove this claim. The squared
margins

```math
\begin{aligned}
(2c/15+1/2)^2-f(b)/450&=(2b+3)/60>0,\\
(b-1/2-8c/15)^2-f(b)/450&=(12b^2-2b-5)/60>0
\end{aligned}
```

give `p^*>-1/2` and `t^*<b-1/2` for the next formal loop state.
The exit formulas are
$`F=t^*+(1-e)/2`$ and $`L_0=p^*+(1-e-2g)/4`$. Hence $`F<b`$ and
$`L_0>-1`$. Integrality gives $L_0\ge0$. Also $F\ge0$, and
$`L_0\le\lfloor F/2\rfloor<b`$. The remaining digits are `p+h`, `floor(F/2)`,
`ceil(F/2)`, `ceil(p/2)`, and `floor(p/2)`. Equation (5) and
`0<=F<b` put all of them in range. Only subtracting h from L_0 or
adding f to F can fail, exactly as (9) states.

For $b\ge4$, the further positive margin

```math
(b-3/2-8c/15)^2-f(b)/450=(12b^2-58b+51)/60
```

gives `F<b-1`, so both f choices are always allowed. The numerator
after `b=s+4` is `12s^2+38s+11`, and the unsquared comparison is
positive there. Thus every accessible base $`b>2`$ has either two or four
exits, according to whether $L_0$ is zero. The two legal base-two states
have respectively two exits at n=0 and one at n=1. In particular the
end of the repeated loop is not a dead end in the complete carry graph.

The `exit_edges(base,n)` routine combines this formula with the exact
matrix jump. This is an accelerated representation of one chain and
all of its first exits. It does not classify arbitrary paths after an
exit or turn the whole all-base graph into a finite graph.

## 5. All-index center terminations on the repeated chain

The exit analysis left two center equations at arbitrary hierarchy
index. The full invariant now settles both, without an index cutoff:

- No legal hierarchy state is an odd center.
- Its next edge is an even center exactly at b=2, n=0. The resulting
  fixed-width core is `[0,0,0,1]`. This core word may have leading zeroes;
  it is a component of the specified shell architecture.

Indeed, an odd center requires `p=4t-2c`. In centered coordinates this
is `z_1=4z_2`, so `Q(z)=60z_2^2`. Combining with (3) gives

```math
f(b)=32(15t-8c)^2. \qquad\text{(10)}
```

An even center requires the next carries to be the self-loop and
`7p+2t=2c`. Its centered line is `2z_2=-7z_1`, so instead

```math
f(b)=32(15p-2c)^2. \qquad\text{(11)}
```

In either case an integer k satisfies `8b^2+29b+38=32k^2`.
Completing the square yields

```math
(16b+29)^2-(32k)^2=-375.
```

For b>=2, put X=16b+29>0 and Y=32|k|>X. Then
`(Y-X)(Y+X)=375`. The complete positive factor pairs with first factor
smaller than the second are `(1,375),(3,125),(5,75),(15,25)`.
Their X values are `187,61,35,5`. Only X=61 gives an integer b>=2,
namely b=2, and then |k|=2. In the odd case,
`15t=8+/-2`, which has no integer solution. In the even case,
`15p=2+/-2` forces p=0 and then t=1. The base-two chain has state
`(0,1)` at n=0 and `(0,0)` at n=1 and then stops, so the stated
even center is the only one.

This settles center termination on the repeated branch for every n.
It leaves arbitrary suffixes after a non-loop exit open. In particular
the known base-27026 five-edge suffix from the first hierarchy state
is consistent with the theorem.

## 6. Exact counting and the chain-length distribution

For any bound B>=2, the number of bases through B supporting n loops is
zero when B<r_n, and otherwise

```math
\left\lfloor{B-r_n\over2^{2n+4}}\right\rfloor+1. \qquad\text{(12)}
```

Thus D_n has natural density `1/2^(2n+4)` among all positive bases.
Conditioned on the accessible boundary class `b=2 mod16`, the limiting
fraction with `N(b)>=n` is `4^(-n)`, and the fraction with `N(b)=n` is
`3/4^(n+1)`. The limiting mean number of loops is 1/3.

For the last assertion, one must justify summing infinitely many
density statements. Formula (12) differs from `B/2^(2n+4)` by at most
one, and only `O(log B)` indices occur by the preceding bit-length
bound. Summing those errors and dividing by the number of accessible
bases gives `O(log B/B)`. The geometric tail then justifies the limit.
This distribution concerns legal prefixes of this chosen branch; it is
not a distribution of Lychrel numbers or accepting cores.

## 7. Evidence, implementation, and limits

The discovery compared 1,501 previously defined exact threshold domains
through n=1500; in each case its minimum already equaled r_n. This finite
observation suggested the theorem but does not prove it. The full norm
identity (3), exact comparisons (4)--(5), and prior integrality theorem
provide the all-index argument.

The new module is `lychrelf/dyadic_chain_acceleration.py`. Its main
operations return the exact maximum legal repetition count, jump to a
specified legal state, and supply the first failed-integrality witness.
The producer and independent validator bind the proof and saved controls:

```bash
python3 scripts/certify_dyadic_chain_acceleration.py
python3 scripts/validate_dyadic_chain_acceleration.py
python3 -m unittest tests.test_dyadic_chain_acceleration -v
```

The independent checks use the original column equations, scalar
coefficient iteration, separate Hensel lifting, and exact polynomial
arithmetic. Large-index controls compare the jump with an independently
iterated recurrence. Full 256-choice column controls check the simplified
exit generator, including the base-two boundary cases. Finite controls
remain separate from the all-index proof. This acceleration handles
one branch and its first exits; subsequent paths and center returns
still require their own analysis.
