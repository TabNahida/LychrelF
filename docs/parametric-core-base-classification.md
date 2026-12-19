# Exact core-base classification with a bounded width and no base cutoff

This note leaves the base symbolic in the exact two-core-map equation

$$
F_{b,\ell+1}(F_{b,\ell}(W))=(b-1)W0.                       \tag{1}
$$

Both intermediate core maps must be defined at their specified widths.
The earlier [core-base theorem](core-base-arithmetic.md) excludes every
odd base and every base divisible by four. The remaining base can therefore
be written $b\equiv2\pmod4$, without imposing a numerical upper bound.

There are two results:

1. **For each fixed finite core-width bound, only finitely many bases can
   satisfy (1).** More strongly, a specified accepting carry path determines
   at most one base. A 2-adic valuation argument proves this for every width.
2. **At widths at most eleven, the complete set of bases is**
   $\{2,26,50,146,482,1286,34706\}$. This is an exact symbolic enumeration
   over all integer bases, rather than a scan through a large base bound.

Base 1286 supplies a width-seven core and satisfies $1286\equiv6\pmod8$.
It therefore disproves the possible modulus-eight necessity suggested by
the earlier finite survey. Its compatible outer shell gives the separate
[complete base-1286 construction](base1286-shell-family.md).
The new short cores in bases 482 and 34706 have no compatible outer shell
of this architecture. A core return alone does not prove a Lychrel family.

An arithmetic classification over **all core widths** and an infinite
sequence of accepting bases remain open in this investigation. No claim
of mathematical novelty is made.

## 1. Keeping the base free

Use the folded state from the [core automaton](core-return-automaton.md):

$$
(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R).
$$

Only $p,t$ are digits; the other eight entries are carry bits. When
$b\equiv2\pmod4$, the four initial states are

$$
\begin{aligned}
Z={}&(0,b-1,0,1,1,0,0,1,1,0),\\
P={}&(b/2,b-1,1,1,1,0,0,1,1,0),\\
Q_0={}&((b+2)/4,(b-2)/2,1,0,0,0,1,1,1,0),\\
Q_1={}&((b+2)/4,b/2,1,0,0,1,1,1,1,0).
                                                               \tag{2}
\end{aligned}
$$

Thus both digit coordinates are rational affine functions of $b$. This
property persists under every fixed choice of the next eight carry bits.
Write these bits with primes. The new high core digit and the required
sum of the two $y$ digits are

$$
S=p-h_L+bh'_L,\qquad \bar x=S+h'_R-bh_R.                  \tag{3}
$$

Eliminating the three pairs of intermediate digits forces the new low
core digit:

$$
4x=S-2\bigl(2\bar x+c_L+c'_R-b(c'_L+c_R)
                   +d_L-bd'_L+t\bigr)
      -e_L-e'_R+b(e'_L+e_R).                              \tag{4}
$$

The intermediate digits are then recomputed from the original equations:

$$
\begin{aligned}
z_L&=x+\bar x+c_L-bc'_L,&z_R&=x+\bar x+c'_R-bc_R,\\
f_L&=z_L+z_R+d_L-bd'_L,&f_R&=z_L+z_R+d'_R-bd_R,\\
y_L&=f_L+t+e_L-be'_L,&y_R&=f_L+t+e'_R-be_R.
                                                               \tag{5}
\end{aligned}
$$

Every one of $x,\bar x,z_L,z_R,f_L,f_R,y_L,y_R$ must be an integer
between zero and $b-1$. The new state is $(x,f_R,c'_L,\ldots,h'_R)$.
There are only $2^8$ carry choices at a symbolic state. No digit or base
is sampled to construct a transition.

### Exact arithmetic progression domains

At each path, the legal bases have the form

$$
b\equiv r\pmod M,\qquad L\le b\le U,                    \tag{6}
$$

where $U$ may be infinite. Initially $r=2,M=4,L=2$.
All affine denominators are powers of two. Existing state coordinates are
integral on their domain, and (3) preserves integrality. Consequently the
only additional integrality condition needed on an edge is for $x$ in
(4); after it holds, every digit in (5) is integral.

For an affine expression $(ab+c)/D$, substitute $b=r+Mk$. Its integrality
becomes

$$
aMk\equiv-(ar+c)\pmod D.                                 \tag{7}
$$

With $g=\gcd(aM,D)$, this has no solution unless $g\mid ar+c$.
Otherwise division by $g$ leaves an invertible coefficient modulo $D/g$,
and hence exactly one residue class for $k$. This updates $r,M$ exactly.
Each digit inequality is a linear inequality in $b$, so it intersects
the current interval with another interval. Rounding its endpoints to
the updated progression preserves exactly the feasible integer bases.
Singleton domains are retained as exact individual bases.

Thus no unions of intervals or omitted residue classes are hidden in
the state representation. A fixed carry choice yields either one exact
domain of the form (6) or no edge.

## 2. Every accepting carry path fixes its base

Write the two symbolic digits as

$$
p=\alpha b+\beta,\qquad t=\gamma b+\delta.
$$

Expanding (3)--(5) gives

$$
\begin{aligned}
4p'&=-3p-2t+bK+C,\\
4t'&=2p-4t+2bJ+D,                                        \tag{8}
\end{aligned}
$$

where $K,J,C,D$ are integers determined solely by the old and new carries.
In particular,

$$
\begin{aligned}
K={}&-3h'_L+4h_R+2c'_L+2c_R+2d'_L+e'_L+e_R,\\
J={}&h'_L+2d'_L-2d_R+e'_L+e_R,\\
C={}&3h_L-4h'_R-2c_L-2c'_R-2d_L-e_L-e'_R,\\
D={}&-2h_L-4d_L+4d'_R-2e_L-2e'_R.
                                                               \tag{9}
\end{aligned}
$$

The even factor multiplying $bJ$ matters in the argument below.

Let $v_2$ be the exponent of two in a nonzero rational number, with
$v_2(0)=+\infty$. At $P$, $v_2(\alpha)=-1$ and
$v_2(\gamma)=0$. At either $Q$ state they are $-2$ and $-1$.
Suppose at some state

$$
v_2(\alpha)=-s,\qquad v_2(\gamma)\ge-s+1,
\qquad s\ge1.                                             \tag{10}
$$

For the base coefficients in the first equation of (8), $-3\alpha$
has valuation $-s$, whereas $-2\gamma$ has valuation at least $-s+2$
and $K$ has nonnegative valuation. The unique term of least valuation
cannot cancel. Division by four therefore gives
$v_2(\alpha')=-s-2$.

In the second equation, $2\alpha$ has valuation $1-s$,
$-4\gamma$ has valuation at least $3-s$, and $2J$ has valuation
at least one. Again the least term is unique, including the case $s=1$.
Consequently

$$
\boxed{v_2(\alpha')=-s-2,\qquad
       v_2(\gamma')=-s-1.}                               \tag{11}
$$

This proves (10) inductively down every fixed carry path that starts at
$P$ or $Q_\delta$, independently of the digit inequalities.

### The central equality cannot hold identically in the base

At an odd center the last scalar equality is

$$
4t-p+2e_L+h_L-b(2e_R+h_R)=0.                              \tag{12}
$$

Its coefficient of $b$ is $4\gamma-\alpha-2e_R-h_R$.
The term $-\alpha$ has strictly smaller valuation than the other terms,
by (10), so this coefficient is nonzero. Equation (12) determines at
most one rational value of $b$; integrality, the domain (6), the equal
center carries, and the central digit bound decide whether it is accepted.

At an even center the two core digits must coincide, $p'=\bar x$.
Using (3), its base coefficient is

$$
\alpha'-\alpha-h'_L+h_R.
$$

By (11), $\alpha'$ has valuation $-s-2$, strictly below every other
term. This coefficient is also nonzero. The remaining even-center
carry equalities can only remove candidates, not introduce a free base.

The zero state $Z$ is the sole exception to the negative-valuation
initial condition. Its transitions are exactly the four initial states
(2), with high digit $b-1$, as proved in the earlier core-base note.
It never accepts an odd center, and none of its outgoing edges accepts
an even center. An accepting path must therefore leave $Z$ for $P$ or
one of the $Q$ states. Repeated visits to $Z$ before that departure
only add outer padding and do not alter the preceding argument.

Every accepting carry path thus fixes at most one base. There are
finitely many paths at a fixed finite width bound, because the initial
set and the eight-bit edge choices are finite. This proves the claimed
finiteness theorem for all bases, using the prior exclusions of odd and
divisible-by-four bases.

This theorem does not bound the total number of accepting bases when
the core width is allowed to grow. It explains why searching for an
infinite base family by varying digits in one fixed finite carry layout
cannot succeed for this precise return equation.

### A useful linear part that is not a full-state invariant

The digit-coordinate linear part in (8) is

$$
A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}.
$$

It has determinant one and preserves
$Q(p,t)=4p^2-2pt+4t^2$: direct multiplication gives
$Q(A(p,t))=Q(p,t)$. Its eigenvalues are
$(-7\pm i\sqrt{15})/8$. However, the carry-dependent affine terms in
(8) are present on actual transitions. The displayed quadratic form is
therefore not asserted to be an invariant of the complete core graph.
This rotation calculation alone supplies neither a global base criterion
nor an infinite family. The valuation argument above avoids that gap.

## 3. Exhaustive symbolic enumeration through width eleven

The script [parametric_core_bases.py](../scripts/parametric_core_bases.py)
implements (2)--(7), the two exact center conditions, and breadth-first
enumeration by folded depth. It retains one path for each identical
symbolic state and exact base domain at a given depth. This merging is
valid for existence: all future transitions and center tests depend only
on that state and domain. It does not enumerate or count all core words.

At depth $d$, odd acceptance has width $2d+1$ and an even accepting edge
has width $2d+2$. Thus the final depth five needs only its odd-center
tests to decide all widths at most eleven.

The empty core is excluded separately: the universal
[base-plus-one checksum](core-period-congruences.md) would require
0=1 modulo b+1 at width zero, which is impossible for every b>=2.

| Folded depth | Odd width | Symbolic states | Edges generated |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 4 | 46 |
| 1 | 3 | 46 | 252 |
| 2 | 5 | 252 | 1,061 |
| 3 | 7 | 1,061 | 4,225 |
| 4 | 9 | 4,225 | 16,712 |
| 5 | 11 | 16,712 | Not needed |

Every accepted domain is a singleton, as the general theorem predicts.
The complete list and one shortest core for each base are:

| Base | Minimum core width | Core digits, most significant first |
| ---: | ---: | --- |
| 2 | 2 | `[0, 1]` |
| 26 | 3 | `[6, 14, 7]` |
| 50 | 7 | `[13, 2, 20, 12, 20, 2, 13]` |
| 146 | 5 | `[36, 10, 92, 9, 37]` |
| 482 | 8 | `[121, 30, 428, 63, 63, 428, 29, 121]` |
| 1286 | 7 | `[322, 722, 20, 528, 20, 722, 322]` |
| 34706 | 11 | `[8676, 19522, 26571, 29417, 8712, 24748, 8711, 29418, 26571, 19521, 8677]` |

No other integer base admits a core of width at most eleven. In particular,
the missing bases 18 and 98 are consistent with the earlier all-width
survey: their minimum widths are eighteen and fourteen, respectively.
Omission from this new table never excludes a wider core.

The [result artifact](../results/parametric_core_bases_width11.json) saves
all 65 retained accepting paths, including affine core digits, every
symbolic state and carry tuple, the resulting integer base, and both
ordinary integer core-map computations. The number 65 counts retained
existential paths after symbolic-state merging, not distinct bases or
the complete accepted word language.

## 4. How the base-1286 witness arises

Start at $Q_1$. The following three carry choices are a complete symbolic
path. The carry order in the last column is
$(c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)$.

| Depth | $p$ | $t$ | Carry bits |
| ---: | --- | --- | --- |
| 0 | $(b+2)/4$ | $b/2$ | `10011110` |
| 1 | $(9b-22)/16$ | $(5b+2)/8$ | `00111001` |
| 2 | $(b-6)/64$ | $(5b-94)/32$ | `00100110` |
| 3 | $(105b+138)/256$ | $(109b+114)/128$ | `00001101` |

The successive exact feasible domains before imposing a center are

$$
\begin{array}{ll}
d=1:& b\equiv6\pmod{16},\quad b\ge6,\\
d=2:& b\equiv6\pmod{64},\quad b\ge70,\\
d=3:& b\equiv6\pmod{256},\quad b\ge262.
\end{array}                                                \tag{13}
$$

At the final state, the $c$ and $d$ pairs agree, and (12) reduces to

$$
4\frac{109b+114}{128}-\frac{105b+138}{256}+2-3b
   =\frac{1286-b}{256}=0.                                \tag{14}
$$

It forces $b=1286$, which lies in the domain (13). The central $y$ digit
is $907$, within the base. Unfolding the three high/low pairs yields

$$
W(b)=\left[
\frac{b+2}{4},\frac{9b-22}{16},\frac{b-6}{64},
\frac{105b+138}{256},\frac{b-6}{64},
\frac{9b-22}{16},\frac{b+2}{4}
\right].                                                 \tag{15}
$$

At the forced base this is the width-seven word in the table. Its value
and exact core-map intermediate values are

```text
w = 1459009988066586642686
z = 1871929019168681649534071
f = 3743862561537575597169193
y = 4810864853971803763873612160
g = 9614255074357265529787175156
```

All four width bounds hold, and
$g=1285\cdot1286^8+1286w$. The core word itself is palindromic;
nonpalindromicity is required of the full shell phases, not of an isolated
core. The separate shell certificate supplies those witnesses.

## 5. Hypotheses rejected by the new structure

The earlier positive bases through 150 all happened to be $2\pmod8$.
The proved base-1286 core has residue six, so this cannot be a universal
necessary condition. The necessary condition $b\equiv2$ or $6\pmod{12}$
from the earlier theorem remains valid.

Another tempting sequence is $b=3\cdot2^r+2$: its terms at $r=3,4,5$
are the accepted bases 26, 50, and 98. A targeted test of the next two
terms rejects that proposed infinite family:

| Base | Complete reachable states | Complete edges | Exact two-map core return |
| ---: | ---: | ---: | --- |
| 194 | 84 | 84 | None at any width |
| 386 | 188 | 188 | None at any width |

These two small numeric graphs are complete; their negative scope is all
widths at those two bases. They were checked to test this explicit
doubling hypothesis, not to enlarge an undirected finite base scan.

The [outer arithmetic criterion](outer-base-arithmetic.md) gives:

| Base | $2b+7$ | Order of $-2$ | Outer-shell conclusion |
| ---: | ---: | ---: | --- |
| 482 | 971 | 97 | No shell: $3\notin\langle-2\rangle$ |
| 1286 | 2579 | 1289 | Shell exists; minimum prefix width 1204 |
| 34706 | 69419 | 4830 | No shell: $3\notin\langle-2\rangle$ |

At base 1286, $3=(-2)^{85}\pmod{2579}$ and
$-1\notin\langle-2\rangle$, giving $1289-85=1204$.
These targeted checks are retained in
[core_base_hypothesis_checks.json](../results/core_base_hypothesis_checks.json).

## 6. Reproduction and independent validation

Run from the repository root:

```bash
python3 scripts/parametric_core_bases.py --max-width 11 \
  --output results/parametric_core_bases_width11.json
python3 scripts/validate_parametric_core_bases.py
```

The [independent checker](../scripts/validate_parametric_core_bases.py)
uses Python's `Fraction` as the domain-membership oracle and the original
numeric digit-loop transition generator as the graph oracle. It does not
use affine division to reconstruct the numeric graph edges. Its saved
[validation record](../results/parametric_core_base_validation.json) reports:

- 8,025,600 exact comparisons of domain membership after integrality,
  inequality, digit-range, and zero-equality restrictions;
- 252 base/depth comparisons of complete reachable state sets over the
  38 bases congruent to two modulo four through 150, together with bases
  194, 386, 482, and 1286;
- 10,590 projected state and odd-center checks, plus 7,023 complete
  numeric edge-set comparisons;
- all 65 retained accepting paths and their 253 edges replayed against
  the numeric generator, including the base-34706 path.

The symbolic construction separately recomputes both core steps with
ordinary fixed-width integer reversal for every saved accepted path.
The finite audits test the implementation; the all-base scope comes from
the exact interval/congruence representation, exhaustive carry choices,
and the necessary-and-sufficient folded carry equations. The finiteness
theorem uses (10)--(12), rather than any extrapolation of the width-eleven
output.

The two all-width hypothesis counterexamples can be reproduced separately:

```bash
PYTHONPATH=scripts python3 - <<'PY'
from probe_core_base_arithmetic import analyze_base
from probe_outer_bases import arithmetic_criterion
for base in (194, 386):
    print(analyze_base(base))
for base in (482, 1286, 34706):
    print(arithmetic_criterion(base))
PY
```
