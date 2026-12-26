# Local separation and failed invariants for palindromic forests

**English** · [简体中文](palindromic-forest-obstructions.zh-CN.md) · [Topic index](topics.md)

The universal boundary-reachable forest property remains open. The
[complete finite-base search](palindromic-core-positive-search.md)
observed three disjoint rooted trees in every tested compatible base,
but neither a general no-merger theorem nor a general no-cycle theorem
has yet been established.

This investigation produces one all-base local result and two precise
obstructions to proposed invariants:

1. In every even base, two distinct successors of a palindromic state
   cannot have a common successor. Thus a two-step merger is impossible,
   even without boundary reachability.
2. Removing the d carries using the coordinate $`r=t+d_L-d_R`$ does not
   give a closed recurrence on the reachable subset, although it cancels
   those carries from the update of $r$ itself.
3. Even on the boundary-reachable base-50 graph, no translation depending
   only on the eight carry bits conjugates every edge to the known fixed
   quadratic rotation. The translation may be an arbitrary function of
   the carries; it need not be affine in the base.

A five-step merger outside the boundary-reachable graph shows why the
local result alone cannot establish the desired forest theorem. These
are mathematical statements with finite implementation audits, not a
new accepting base or a novelty claim. No larger base-range scan was
performed for this investigation.

## 1. A signature separates immediate forks

Use the palindromic folded state

```math
S=(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R),
```

with digit coordinates $p,t$, carry bits, and $`h_L\ne h_R`$. Let the
base $b\ge2$ be even. Define the two-bit signature

```math
\sigma(S)=(c_L,d_R). \qquad\text{(1)}
```

The [inverse recurrence](palindromic-core-positive-search.md#3-exact-inverse-equations)
has an immediate consequence: all predecessors of a fixed target have
the same signature. Indeed, for target

```math
T=(x,f_R,c'_L,c'_R,d'_L,d'_R,e'_L,e'_R,h'_L,h'_R),
```

put $`v=f_R-d'_R`$. The digit bounds uniquely determine $d_R$ by

```math
d_R=\begin{cases}
1,&v=-1,\\
0,&v=b-1,\\
d'_L,&0\le v\le b-2.
\end{cases}
```

Then $Z=v+bd_R$ is fixed, and evenness of the base gives

```math
c_L=(Z-c'_R)\bmod2. \qquad\text{(2)}
```

Thus neither entry of (1) depends on which predecessor survives.

Conversely, the [forward recurrence](palindromic-core-recurrence.md)
shows that any two distinct successors of a fixed source have different
signatures. In the ordinary case they differ in $d'_R$, while all other
carry bits agree. In the $Z=b-1$ boundary case, $d'_R$ is fixed and
the two successors differ in $c'_L$.

Suppose two distinct successors $U,V$ of $S$ had a common successor
$T$. Forward separation would give $\sigma(U)\ne\sigma(V)$, whereas
inverse uniqueness of the signature at $T$ would give
$\sigma(U)=\sigma(V)$. This contradiction proves

```math
\boxed{\text{There are no two distinct length-two paths from the
same state to the same state in any even base.}} \qquad\text{(3)}
```

The two occurrences of "same state" in (3) mean a common starting
state and a common ending state; the start and end need not equal one
another. No valid outer boundary is assumed. The even-base restriction
matters to this argument: in an odd base the parity formula for $c_L$
also depends on the candidate $c_R$.

This is a local obstruction to a merger. It does not say that paths
cannot merge after more steps, and it does not exclude a directed cycle.

## 2. A five-step merger limits the local argument

In base six, the following two paths have a common start and end and
disjoint interior vertices. Each row is a full state in the order above.

| Step | First path | Second path |
| ---: | --- | --- |
| 0 | `(1,1,0,1,1,0,1,0,0,1)` | `(1,1,0,1,1,0,1,0,0,1)` |
| 1 | `(5,1,1,1,0,0,0,0,1,0)` | `(5,2,1,1,0,1,0,0,1,0)` |
| 2 | `(1,2,1,0,0,1,0,0,0,1)` | `(3,0,1,1,1,0,0,0,0,1)` |
| 3 | `(2,1,0,0,1,0,0,1,1,0)` | `(4,4,1,0,0,1,0,1,1,0)` |
| 4 | `(0,4,0,0,0,0,1,1,0,1)` | `(0,3,0,0,1,0,1,1,0,1)` |
| 5 | `(2,4,0,0,0,0,1,1,1,0)` | `(2,4,0,0,0,0,1,1,1,0)` |

All ten edges satisfy the original column equations. Every displayed
vertex is outside the complete base-six graph reachable from valid
outer boundaries. This is therefore a counterexample to a universal
no-merger claim on all admissible states, but not a counterexample to
the boundary-reachable forest conjecture.

The previously recorded six-cycle gave the analogous warning for
acyclicity. Together these examples show that both parts of a forest
proof must use more than digit admissibility and local degree bounds.

## 3. Cancelling d carries in one coordinate does not remove them

A promising coordinate for the ordinary region is

```math
r=t+d_L-d_R. \qquad\text{(4)}
```

Here "ordinary" means $`d'_L=d_R`$ and $`c'_L=c_R`$. Set

```math
Y=p-h_L+bh_R,\qquad
K=\frac{Y-e_L-e'_R}{2}+be_R.
```

The forced e-carry formula gives $f_L=K-t$. Since
$`f_R=f_L-d_L+d'_R`$ in the ordinary case,

```math
\begin{aligned}
r'&=f_R+d'_L-d'_R\\
  &=f_L-d_L+d_R\\
  &=K-r.
\end{aligned}
\qquad\text{(5)}
```

Thus the d carries cancel from this coordinate's update. However,
the first-addition sum still obeys

```math
Z=f_L-d_L+bd_R=r'+(b-1)d_R, \qquad\text{(6)}
```

and hence

```math
c'_R=(Z-c_L)\bmod2,\qquad
p'=\frac{Z-c_L-c'_R+2bc_R}{2}-p. \qquad\text{(7)}
```

The old right d carry still affects the next p digit and c carry.

This is not merely a theoretical concern. In base 50, both

```text
S0 = (2,31,0,0,0,0,1,1,0,1)
S1 = (2,32,0,0,0,1,1,1,0,1)
```

are reachable from the same valid initial state. They have the same
projection

```math
(p,r,c_L,c_R,e_L,e_R,h_L,h_R)=(2,31,0,0,1,1,0,1).
```

Every outgoing edge from either source is ordinary. After projection,
the complete successor sets are nevertheless different:

```math
\begin{aligned}
S_0&:\quad\{(20,44,0,0,1,1,1,0)\},\\
S_1&:\quad\{(44,44,0,1,1,1,1,0)\}.
\end{aligned}
```

The two projected updates agree in $r'$ exactly as (5) predicts, but
disagree in $p'$ and $c'_R$. Therefore simply dropping both d bits is
not an exact quotient, even on reachable states with no exceptional
carry transition. Formula (5) may still be useful in an invariant that
retains the missing bit or additional history.

## 4. The fixed-rotation centering hypothesis

Eliminating the local columns gives the affine digit recurrence

```math
v'=Av+\delta_b(c,c'),\qquad
v=\binom pt,\qquad
A=\begin{pmatrix}-3/4&-1/2\\1/2&-1\end{pmatrix}, \qquad\text{(8)}
```

where $c,c'$ denote the eight carry bits. To make its dependence
explicit, the two translation coordinates are

```math
\begin{aligned}
4\delta_p={}&-h_L-e_L-e'_R-2d_L-2c_L-2c'_R\\
 &+b(h_R+2e_R+2d'_L+2c'_L+2c_R),\\
2\delta_t={}&-h_L-e_L-e'_R-2d_L+2d'_R\\
 &+b(h_R+2e_R+2d'_L-2d_R).
\end{aligned} \qquad\text{(9)}
```

The homogeneous part preserves

```math
Q(p,t)=4p^2-2pt+4t^2.
```

A plausible approach to the forest property was to seek a carry-dependent
translation $z=v+q(c)$ such that every boundary-reachable edge obeyed
$z'=Az$. At a fixed base this requires

```math
q(c')=Aq(c)-\delta_b(c,c'). \qquad\text{(10)}
```

The earlier all-admissible-state centering obstruction did not decide
this reachable-only hypothesis. The following counterexample does.

## 5. A reachable-only contradiction in base 50

Use eight-bit strings in the order
$`c_Lc_Rd_Ld_Re_Le_Rh_Lh_R`$. Every edge in this table is reachable
from a valid base-50 outer boundary. The two chains have the same
starting and ending carry strings and the same length three.

| Chain | Carry edge | Actual digit pair edge $(p,t)\to(p',t')$ | $\delta_p$ | $\delta_t$ |
| --- | --- | --- | ---: | ---: |
| L | `10001110 -> 00001101` | `(13,24) -> (2,31)` | $95/4$ | $97/2$ |
| L | `00001101 -> 00011110` | `(2,31) -> (20,45)` | $37$ | $75$ |
| L | `00011110 -> 00101001` | `(20,45) -> (12,14)` | $99/2$ | $49$ |
| R | `10001110 -> 00011101` | `(13,24) -> (2,32)` | $95/4$ | $99/2$ |
| R | `00011101 -> 00111110` | `(2,45) -> (38,31)` | $62$ | $75$ |
| R | `00111110 -> 00101001` | `(38,31) -> (5,36)` | $49$ | $48$ |

The second chain concatenates only in **carry space**: its first edge
ends at digit pair `(2,32)`, while its second begins at `(2,45)`.
Both actual states and their edges are boundary-reachable. That is
sufficient for (10), because $q$ is assumed to depend only on carries.
No numerical path or merger is asserted by concatenating these edges.

Composing $v'=Av+\delta$ along a carry chain gives

```math
v_3=A^3v_0+D,\qquad D=A^2\delta_1+A\delta_2+\delta_3.
```

Exact arithmetic gives

```math
D_L=\binom{2183/64}{259/32},\qquad
D_R=\binom{1007/64}{651/32},\qquad
D_L-D_R=\binom{147/8}{-49/4}\ne0. \qquad\text{(11)}
```

But (10) on each length-three carry chain would require

```math
q(c_{\mathrm{end}})=A^3q(c_{\mathrm{start}})-D.
```

The two chains have identical endpoints, so their $D$ vectors would
have to agree. Equation (11) is a contradiction. Therefore no such
carry-dependent translation exists even for the fixed base 50 and
only its boundary-reachable edges.

This does not exclude nonlinear invariants, translations with additional
memory, or a different linear part. It excludes the specific attractive
route of obtaining the preserved quadratic form by shifting the digits
according to their current carry bits alone.

## 6. Independent checks and remaining question

The [certificate script](../scripts/probe_palindromic_forest_invariants.py)
uses the independent solver that enumerates all 256 next-carry choices,
then filters by the actual palindrome condition `high == p`.
It checks every admissible state in bases 2, 4, 6, 8, and 10:

- 28,160 states;
- 5,680 two-successor pairs with distinct signatures and no common
  successor;
- 4,848 two-predecessor pairs with equal signatures.

It also checks the ten merger edges directly, reconstructs complete
boundary-reachable graphs in bases six and 50, stores a valid boundary
path to every source in the centering certificate, and evaluates all
translations as exact rational numbers. The r-coordinate counterexample
is checked using complete successor sets, rather than chosen edges.
Source hashes are retained in the
[result record](../results/palindromic_forest_invariants.json).

```bash
python3 scripts/probe_palindromic_forest_invariants.py
```

The broad forest conjecture is unresolved. A successful proof must
distinguish the boundary-reachable subset from the explicit base-six
merger and cycle components, while retaining more information than
the two unsuccessful coordinate reductions above. No finite search
result in this note is being used as an all-base forest proof.
