# Modular carry centering: a four-step obstruction and finite positive cases

**English** · [简体中文](modular-carry-centering.zh-CN.md) · [Topic index](topics.md)

The earlier [forest investigation](palindromic-forest-obstructions.md)
excluded a carry-only translation to a fixed rotation over the rationals
at base 50. Its displayed conflicting translation difference was
$(147/8,-49/4)$, which vanishes modulo $49=b-1$. Thus that argument did
**not** exclude modular centering. This note resolves the gap with a
different, four-step reachable path.

**Result.** On the boundary-reachable palindromic base-50 core graph,
no function of the eight current carries can translate the digit
recurrence to its fixed rotation modulo 7, and therefore none can do so
modulo 49. This is a restriction on a proposed invariant, not a claim
about the existence of base-50 Lychrel numbers: constructive families
in that base are already available.

The same finite investigation finds and verifies modular centerings on
the complete boundary-reachable graphs in bases 14, 26, 98, 146, 326,
and 1634. Consequently the failed universal route still supplies useful
finite-base invariants. No all-base criterion follows from these cases.

## 1. Which equation must be solved?

Use $`S=(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)`$ and let $c$ denote its
eight carry bits. For a palindromic inward edge,

```math
v'=Av+\delta_b(c,c'),\qquad
v=\binom pt,\qquad
A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}.
```

The translation, derived from the addition columns, is

```math
\begin{aligned}
4\delta_p={}&-h_L-e_L-e'_R-2d_L-2c_L-2c'_R
 +b(h_R+2e_R+2d'_L+2c'_L+2c_R),\\
2\delta_t={}&-h_L-e_L-e'_R-2d_L+2d'_R
 +b(h_R+2e_R+2d'_L-2d_R).
\end{aligned}
```

For every even base, 2 and 4 are units modulo the odd number $m=b-1$.
Since $b\equiv1\pmod m$, the desired substitution $z=v+q(c)$ requires

```math
q(c')-Aq(c)=-\delta_1(c,c')\pmod m. \qquad\text{(1)}
```

There are two distinctions to retain. First, the set of reachable carry
edges still depends on the actual base; setting $b=1$ in the translation
does not replace that graph. Second, solving (1) over $\mathbb Q$ does
not solve it modulo $m$ if a denominator is not a unit. A different
rational solution can sometimes avoid a denominator, so even a failed
reduction of one solution need not prove impossibility.

## 2. A genuine reachable four-step path

In base 50, the following is a single path of actual folded states;
consecutive digit coordinates agree as well as the carries.

| Step | $(p,t)$ | $`c_Lc_Rd_Ld_Re_Le_Rh_Lh_R`$ |
| ---: | --- | --- |
| 0 | $(2,31)$ | `00001101` |
| 1 | $(20,45)$ | `00011110` |
| 2 | $(12,15)$ | `00111001` |
| 3 | $(20,14)$ | `00100110` |
| 4 | $(2,44)$ | `00001101` |

Its first state is reached in one edge from the valid initial state
$(13,24,1,0,0,0,1,1,1,0)$. All five states are therefore
boundary-reachable. The eight carry bits at steps zero and four agree,
while the digit vectors differ by $(0,13)$.

Modulo 7,

```math
A=\begin{pmatrix}1&3\\4&6\end{pmatrix},\qquad
A^2=-I,\qquad A^4=I. \qquad\text{(2)}
```

If a carry-only centering existed, applying its homogeneous recurrence
along this path would give $`z_4=A^4z_0=z_0`$. Equal endpoint carries
cancel their centers, forcing $`v_4=v_0\pmod7`$. Instead,

```math
v_4-v_0=(0,13)\equiv(0,6)\ne(0,0)\pmod7. \qquad\text{(3)}
```

This is the contradiction. Reduction modulo 7 is a well-defined ring
homomorphism from arithmetic modulo 49, so it also excludes a centering
modulo 49. The path is not a cycle of full states and does not contradict
the conjectured forest property.

As a separate check, the exact composed affine translation is

```math
D=A^3\delta_0+A^2\delta_1+A\delta_2+\delta_3
 =\binom{-1631/64}{1669/32}
 \equiv\binom06\pmod7.
```

This agrees with (2)--(3) and checks the orientation of every edge.

## 3. What the rational probes actually establish

The durable script reconstructs each graph from the independent solver
that enumerates all 256 next-carry choices. It then solves (1) over
$\mathbb Q$ with the base formally specialized to one. It checks each
positive solution by substitution in every edge equation. When a
contradiction occurs, the artifact retains exact row multipliers whose
linear combination has zero variable coefficients and a nonzero right
side. No floating-point rank decisions are used.

| Actual base | Reachable full states | Distinct carry edges | Rational specialization | Denominator lcm of saved solution | Modular reduction |
| ---: | ---: | ---: | --- | ---: | --- |
| 2 | 12 | 8 | consistent | 64 | trivial modulus 1 |
| 14 | 15 | 11 | consistent | 16 | verified modulo 13 |
| 26 | 12 | 8 | consistent | 16 | verified modulo 25 |
| 50 | 46 | 42 | unique solution | 896 | impossible modulo 49 by Section 2 |
| 98 | 18 | 14 | consistent | 64 | verified modulo 97 |
| 146 | 28 | 24 | consistent | 64 | verified modulo 145 |
| 326 | 18 | 14 | consistent | 16 | verified modulo 325 |
| 1286 | 38 | 34 | inconsistent | — | not decided here |
| 1634 | 18 | 14 | consistent | 64 | verified modulo 1633 |

For each positive modular case, all denominators of the saved rational
solution are units. The script explicitly checks the reduced solution
against every actual-base edge, and saves the centers in carry-vertex
order. The quadratic identity

```math
Q(Av)=Q(v),\qquad Q(p,t)=4p^2-2pt+4t^2
```

then proves that $Q(v+q(c))\pmod{b-1}$ is invariant along that graph.
This is an exact statement on the complete finite graph in the stated
base, not an interpolation to other bases. Centers on isolated carry
vertices need not be specified because there is no edge to constrain.

For base 1286, the rational contradiction has residual $45/32$ in the
recorded elimination. Rational inconsistency alone is not promoted to a
modular contradiction here. For base 50, the unique rational solution's
denominator contains 7; the direct path proof supplies the conclusion
that a denominator observation alone would not justify.

## 4. Earlier failed probes, validation, and scope

The [historical exploration record](../results/modular_carry_centering_exploration.json)
preserves the initial scripts and their terminal output verbatim,
including their original temporary paths. The initial union of
admissible edges from even bases 2 through 10 contained 1,024
palindromic carry edges, or 4,792 edges without that restriction.
Both an affine-in-bits ansatz and an arbitrary function of carries
failed the rational specialization on those unions. Those elimination
diagnostics did not save contradiction multipliers and are retained as
exploration, not used as modular proof certificates.

Restricting to boundary-reachable edges changed the outcome, motivating
the finite-base table above. Earlier free-variable choices produced
different denominators in underdetermined systems; this illustrates why
one cannot infer a modular obstruction merely from the first rational
solution obtained. The nonunit denominator in the unique base-50 case
led to the four-step path, which resolves that case independently.

The [durable certificate](../results/modular_carry_centering.json) checks
205 boundary-reachable states across nine bases, all their edges against
the displayed affine recurrence, all solved rational equations, every
claimed modular reduction, and the path in Section 2. Source hashes
bind the generator and its independent column solver.

```bash
python3 scripts/probe_modular_carry_centering.py
```

The universal forest question remains open. Current-carry centering
with this fixed matrix fails universally even modulo $b-1$, while the
verified finite positive cases may still help organize their reachable
components. Additional carry history, nonlinear invariants, or a
different linear part are not excluded.
