# Positive search and the inverse palindromic recurrence

**English** · [简体中文](palindromic-core-positive-search.zh-CN.md) · [Topic index](topics.md)

The complete palindromic core graphs have been searched in all 833,334
bases $b\equiv2\pmod{12}$ with $2\le b\le10^7$. There is no core-width
cutoff and no incomplete graph in this run. The only accepting bases are
the already known

```math
\boxed{2,\ 50,\ 1286.}
```

All three satisfy the exact outer-shell criterion. This search did not
produce a new positive construction. Its structural companion is an
all-base inverse theorem: in every integer base $b\ge2$, every admissible
palindromic folded state has at most two predecessors. Moreover, in
$b\equiv2\pmod4$ the three nonzero outer-boundary states are sources
in the entire admissible palindromic graph.

The finite graphs also reveal an exact forest property throughout the
searched range. This is not yet a universal theorem. In fact, a concrete
six-cycle in base six disproves acyclicity on all admissible states;
the distinction between admissible and boundary-reachable states is
essential. No novelty claim is made.

## 1. Why these bases and this test order

The [quadratic-character obstruction](outer-quadratic-obstructions.md)
already proves that a compatible four-step shell of this architecture
requires $b\equiv2\pmod{12}$. Thus the search includes every possible
compatible base up to the stated bound. This congruence alone is not
sufficient for an outer shell or a returning core.

The [two-successor recurrence](palindromic-core-recurrence.md) makes
core-graph construction inexpensive. In contrast, the existing exact
`arithmetic_criterion` can enumerate a multiplicative orbit whose length
is linear in the base. The search therefore checks complete core graphs
first and runs that criterion only on positive core bases. This preserves
the conjunction exactly: a base without a palindromic core cannot be a
compatible positive, regardless of its outer shell.

For $b\equiv2\pmod4$, put $q=b/2$, an odd integer. The three nonzero
initial states have the closed forms

```math
\begin{aligned}
C&=(q,b-1,1,1,1,0,0,1,1,0),\\
A&=((q+1)/2,q-1,1,0,0,0,1,1,1,0),\\
B&=((q+1)/2,q,1,0,0,1,1,1,1,0).
\end{aligned} \qquad\text{(1)}
```

These are the previously derived symbolic boundary states evaluated
at a numeric base; the scan does not loop over all possible first
digits. The fourth, zero boundary state has $p=0$ and $`(h_L,h_R)=(1,0)`$.
Its required next $y$ sum is negative, and its odd-center test also
fails, so it can be omitted from this restricted search.

Breadth-first expansion continues until every reachable state has been
expanded. The finite bound is $128b^2$ admissible states. A separate
practical limit of 10,000 discovered states per base would mark a graph
as incomplete, never as a negative; no graph approached that limit.

## 2. Search result and positive certificates

The [search artifact](../results/palindromic_core_scan_10000000.json)
records:

| Quantity | Result |
| --- | ---: |
| Complete base graphs | 833,334 |
| Incomplete graphs | 0 |
| Reachable states, excluding the dead zero boundary | 14,166,827 |
| Directed edges | 11,666,825 |
| Largest individual graph | 131 states, at base 3,844,670 |
| Largest shortest state depth | 20 |
| Observed runtime | About 23 seconds |

The accepting witnesses and exact outer-prefix widths are:

| Base | Shortest palindromic core | Core width | Minimum outer-prefix width |
| ---: | --- | ---: | ---: |
| 2 | `[1,0,1]` | 3 | 2 |
| 50 | `[13,2,20,12,20,2,13]` | 7 | 36 |
| 1286 | `[322,722,20,528,20,722,322]` | 7 | 1,204 |

Each accepted word is reconstructed from a shortest state path and
checked in the original fixed-width core equations. All intermediate
width constraints are checked. An independent scalar outer recurrence
agrees with the group criterion and its minimum prefix width.

The result excludes further compatible **palindromic-core** bases up
to $10^7$ within this exact architecture. It does not exclude
nonpalindromic cores, longer return periods, or other Lychrel structures.
In particular, this negative result does not conflict with positive
unrestricted core searches in the same base interval.

The artifact retains a histogram of graph sizes and depths, successive
record-size graphs, block totals, every positive witness, and a SHA-256
digest of the ordered per-base summaries. Its digest format is specified
in the artifact so that a rerun is directly comparable without retaining
millions of individual states.

## 3. Exact inverse equations

Use the same state notation as the forward recurrence. Suppose the
target is

```math
T=(x,f_R,c'_L,c'_R,d'_L,d'_R,e'_L,e'_R,h'_L,h'_R),
```

with its two digit coordinates in $`[0,b-1]`$, all other coordinates bits,
and $`h'_L\ne h'_R`$. We recover every possible predecessor

```math
S=(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R).
```

The final carry pair must swap, and the forward digit-difference lemma
forces $`e'_L=e_R`$. Thus

```math
h_L=h'_R,\qquad h_R=h'_L,\qquad e_R=e'_L. \qquad\text{(2)}
```

Write $M=b-1$ and set

```math
v=f_R-d'_R,\qquad Z=z_L+z_R=v+bd_R.
```

Here $-1\le v\le M$. Requiring $`Z\in[0,2M]`$ and
$`f_L=Z+d_L-bd'_L\in[0,M]`$ forces

```math
\boxed{
d_R=\begin{cases}
1,&v=-1,\\
0,&v=M,\\
d'_L,&0\le v\le b-2.
\end{cases}}
 \qquad\text{(3)}
```

This is the reversed version of the forward forced $d'_L$ rule. At
the lower extreme, $d_R=0$ makes $Z$ negative; at the upper extreme,
$d_R=1$ makes $`Z>2M`$. In the interior, choosing $`d_R\ne d'_L`$
moves $f_L$ outside the digit range for either bit $d_L$.
Consequently $Z$ is unique. If $Z=M$, digit bounds further force

```math
d_L=d'_L. \qquad\text{(4)}
```

Otherwise $d_L$ has at most the two candidate values zero and one.

The first-addition sum and difference are

```math
\begin{aligned}
Z&=2(x+p)+c_L+c'_R-b(c'_L+c_R),\\
z_L-z_R&=c_L-c'_R-b(c'_L-c_R).
\end{aligned}
```

For each proposed $c_R$, parity fixes

```math
c_L=(Z-c'_R+b(c'_L+c_R))\bmod2. \qquad\text{(5)}
```

The base term can be omitted when $b$ is even. It must be retained
inside the candidate loop for odd bases: at the exceptional choice it
has odd multiplier, so the two candidates can have different $c_L$.

The digit-difference lemma fixes $`c_R=c'_L`$ unless $Z=M$.
At $Z=M$, the only additional candidate is

```math
c_R=1-c'_L,\quad\text{possible only if }c'_L\ne c'_R. \qquad\text{(6)}
```

For each candidate $c_R$, recover

```math
p=\frac{Z-c_L-c'_R+b(c'_L+c_R)}2-x. \qquad\text{(7)}
```

Require $`p,z_L,z_R`$ to be digits. Then set

```math
Y=p-h_L+bh_R,
```

and require $0\le Y\le2M$. Since the $h$ pair is unequal, this
legal sum cannot equal $M$. The remaining two predecessor coordinates
are forced:

```math
\boxed{
e_L=(Y-e'_R)\bmod2,\qquad
t=\frac{Y-e_L-e'_R}{2}+be_R-f_L.
} \qquad\text{(8)}
```

Reconstruct $`f_L,y_L,y_R`$ from the column equations and retain the
candidate precisely when they and $t$ are digits. Every retained
candidate satisfies all original equations. Conversely, those equations
force (2)--(8), so no predecessor is omitted.

If $Z\ne M$, only $d_L$ can branch. If $Z=M$, (4) fixes $d_L$
and only $c_R$ can branch. Therefore

```math
\boxed{\text{Every admissible palindromic state has at most two
predecessors in every integer base }b\ge2.}
```

Together with the previous forward theorem, both indegree and outdegree
are at most two in every even base. The inverse result additionally
covers odd bases, where actual boundary-return cores are already
excluded by a separate theorem. Neither bound is an injectivity claim.
For example, in base
two the target `(0,1,0,0,0,1,0,0,1,0)` has the two predecessors
`(0,0,0,0,1,0,0,0,0,1)` and `(0,1,0,0,0,0,0,0,0,1)`.

## 4. The nonzero initial states are genuine sources

There is a useful boundary consequence of the inverse formulas. For
every $b\equiv2\pmod4$, none of the three states in (1) has a
predecessor in the entire admissible palindromic graph.

For targets $A$ and $B$, equation (3) gives $Z=q-1$. Since $q$ is
odd, (5) gives $c_L=0$; there is no $Z=M$ exception, so $c_R=1$.
Equation (7) then gives

```math
p=\frac{q-1+2b}{2}-\frac{q+1}{2}=b-1.
```

For target $C$, $Z=M$, $c_L=0$, and $`c'_L=c'_R=1`$ precludes
the exceptional choice in (6). Hence $c_R=1$ and again

```math
p=\frac{M-1+2b}{2}-q=b-1.
```

All three targets have $`(h'_L,h'_R)=(1,0)`$, so any predecessor
would have $`(h_L,h_R)=(0,1)`$. Its required sum would be

```math
Y=p+b=2b-1>2M,
```

a contradiction. This source theorem holds at all widths and all
bases in the stated residue class.

## 5. Observed forests, and a failed stronger hypothesis

Every completed numeric graph has three distinct roots from (1).
They have no incoming edges by the source theorem. Every other vertex
is reachable from them and must have at least one incoming edge, so

```math
E_b\ge V_b-3. \qquad\text{(9)}
```

The recorded aggregate counts satisfy exactly

```math
11{,}666{,}825=14{,}166{,}827-3\cdot833{,}334.
```

Since every individual defect in (9) is nonnegative, the zero aggregate
defect forces $`E_b=V_b-3`$ for every searched base. Every non-root
therefore has precisely one incoming edge. A reachable directed cycle
would require an extra incoming edge at its first entry, and a merger
would also give indegree at least two. Both are impossible. Thus every
searched graph is exactly three disjoint rooted trees.

In these finite graphs, shortest depth is also the unique path depth.
The observed maximum of 20 therefore bounds all reachable paths in
the run, not just their shortest representatives. This forest conclusion
is exact for the searched interval. It has not been proved for all bases.

A tempting stronger hypothesis was that **all admissible states**, not
just boundary-reachable ones, formed an acyclic graph. It is false.
In base six the following six states form a directed cycle, with the
last returning to the first:

```text
(2,5, 0,0,0,1,1,1,1,0)
(1,1, 0,1,1,0,1,0,0,1)
(5,1, 1,1,0,0,0,0,1,0)
(1,2, 1,0,0,1,0,0,0,1)
(2,1, 0,0,1,0,0,1,1,0)
(0,4, 0,0,0,0,1,1,0,1)
```

Every edge satisfies the independent original column equations. The
cycle is disjoint from the complete graph reachable from the valid
base-six boundary. It gives no returning core or Lychrel construction.
Its purpose is to delimit a possible future proof: a universal forest
argument must use boundary reachability or an invariant it supplies;
degree bounds and digit admissibility alone are insufficient.

## 6. Independent validation and reproduction

The [inverse implementation](../scripts/palindromic_core_inverse.py)
is compared with incoming edges constructed by the independent
256-carry solver for every admissible state in bases two through ten:
49,152 target-state comparisons. Both branching types and empty
predecessor sets are included.

The [validation script](../scripts/validate_palindromic_core_positive_search.py)
also checks:

- the closed-form boundary states against the original digit-enumerating
  boundary generator in 51 bases;
- complete independent graph reconstruction in 47 selected bases,
  including every positive, every successive graph-size record, small
  controls, and regularly spaced block endpoints: 1,392 states and
  1,251 edges;
- all three positive words in the original scalar core equations and
  their outer results against the independent scalar recurrence;
- every edge of the base-six cycle and its disjointness from valid
  boundary reachability.

The large scan itself is reproducible but was not rerun independently
in its entirety. The sampled graph audits, exhaustive small-state
recurrence comparisons, and mathematical transition proofs have distinct
roles and should not be conflated.

```bash
python3 scripts/scan_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_positive_search.py
```

The [validation record](../results/palindromic_core_positive_search_validation.json)
preserves the selected bases, the explicit failed-hypothesis cycle, and
source hashes of the scan artifact and its recurrence/validation code.
The next useful structural target is a characterization of the
boundary-reachable subset that explains its observed forest property;
increasing the numerical bound alone would not establish that property
universally or supply a new positive construction.
