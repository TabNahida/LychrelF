# A sharp four-successor recurrence for unrestricted returning cores

**English** · [简体中文](core-return-recurrence.zh-CN.md) · [Topic index](topics.md)

In every integer base $b\ge2$, **every admissible folded digit/carry state has at
most four successors** in the exact two-core-map return automaton. This
holds without a palindrome restriction and without requiring reachability
from an outer boundary. Four successors occur at the zero initial state
in every base, so the bound is sharp.

The resulting search completes the following classification: among bases
2 through 2000, the specified outer shell and exact four-step core return
are simultaneously possible exactly in

```text
2, 26, 50, 98, 146, 950, 1010, 1106, 1286, 1502, 1538, 1634.
```

This classification concerns this architecture. For example, the known
base-four construction uses another architecture and is unaffected. Six
of these bases supply [newly recorded complete families](discovered-shell-families.md).
No literature novelty or decimal Lychrel existence is claimed.

## 1. Exact state and equations

Use the [original folded automaton](core-return-automaton.md) for

```math
F_{b,\ell+1}(F_{b,\ell}(w))=(b-1)b^{\ell+1}+bw,
```

with both intermediate maps defined at their specified widths. Its state
is

```math
s=(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R),
```

where $`p,t\in\{0,\ldots,b-1\}`$ and the other eight entries are bits.
Write $M=b-1$. For new low and high core digits $x,\bar x$, an edge must
satisfy

```math
\begin{aligned}
z_L&=x+\bar x+c_L-bc'_L,&z_R&=x+\bar x+c'_R-bc_R,\\
f_L&=z_L+z_R+d_L-bd'_L,&f_R&=z_L+z_R+d'_R-bd_R,\\
y_L&=f_L+t+e_L-be'_L,&y_R&=f_L+t+e'_R-be_R,\\
p&=y_L+y_R+h_L-bh'_L,&\bar x&=y_L+y_R+h'_R-bh_R.
\end{aligned} \qquad\text{(1)}
```

Every displayed $x,z,f,y$ quantity is a digit. Primed carries are bits.
The new state is
$`(x,f_R,c'_L,c'_R,d'_L,d'_R,e'_L,e'_R,h'_L,h'_R)`$.
We eliminate choices from the last pair of equations toward the first.

## 2. The digit-difference lemma

Suppose digits $u,v$ satisfy

```math
u-v=a-a'-b(c'-c),\qquad a,a',c,c'\in\{0,1\}.
```

If $c'\ne c$, the digit bound $`|u-v|\le M`$ forces the small carry
difference to cancel one unit of the base term. Consequently
$`\{u,v\}=\{0,M\}`$ and $u+v=M$. Thus, when the sum is not $M$,
the outgoing carry on the left equals the incoming carry on the right.

When the sum is $M$, the alternative $c'=1-c$ can be legal only when
$a\ne c$, and then $a'=1-a$. Direct substitution gives the extreme
digit pair in that case. If $c'=c$, the parity of the sum fixes $a'$;
it equals $1-a$ in an even base and $a$ in an odd base. Retaining
the digit checks also covers all small-base and boundary cases.

This is the same local mechanism used in the
[palindromic recurrence](palindromic-core-recurrence.md), but the high core
digit is now unrestricted.

## 3. The h layer has two ordinary choices or one boundary choice

Put $`A=p-h_L\in[-1,M]`$ and $`S_y=y_L+y_R`$. Equation (1) gives

```math
S_y=A+bh'_L,\qquad \bar x=A+b(h'_L-h_R)+h'_R.
```

The complete possibilities are:

| Condition | $h'_L$ | $h'_R$ | $S_y$ |
| --- | --- | --- | --- |
| $0\le A\le b-2$ | $h_R$ | either bit | $A+bh_R$ |
| $A=-1$ | 1 | $h_R$ | $M$ |
| $A=M$ | 0 | $h_R$ | $M$ |

For the first row, changing $`h'_L-h_R`$ away from zero would put
$\bar x$ outside the digit range. The endpoint rows follow by the same
inequality, using $0\le S_y\le2M$. In particular, the ordinary row
never has $S_y=M$.

## 4. The e layer leaves at most two combined h/e choices

Adding the two $y$ equations yields

```math
S_y=2(f_L+t)+e_L+e'_R-b(e'_L+e_R).
```

For each choice of $e'_L$, parity fixes

```math
e'_R=(S_y-e_L+b(e'_L+e_R))\bmod2. \qquad\text{(2)}
```

The difference lemma gives the choices

```math
e'_L=e_R,
\quad\text{and additionally }e'_L=1-e_R
\text{ only if }S_y=M\text{ and }e_L\ne e_R. \qquad\text{(3)}
```

For each choice,

```math
f_L=\frac{S_y-e_L-e'_R+b(e'_L+e_R)}2-t \qquad\text{(4)}
```

is forced. Check $`f_L,y_L,y_R`$ as digits. The numerator in (4) is even
by (2).

In even bases the base term in (2) disappears. It must be retained in
odd bases: the exceptional choice of $e'_L$ can change the parity.

There are at most two combined choices: the ordinary $h$ row has two
choices and only one $e'_L$; either boundary $h$ row has one choice and
at most two values of $e'_L$. The two sources of branching cannot occur
together.

## 5. The d/c layers contribute at most two choices

Let $`D=f_L-d_L\in[-1,M]`$ and $`S_z=z_L+z_R`$. From (1),

```math
S_z=D+bd'_L,\qquad f_R=D+b(d'_L-d_R)+d'_R.
```

The digit range of $f_R$ forces

```math
d'_L=\begin{cases}
1,&D=-1,\\
0,&D=M,\\
d_R,&0\le D\le b-2.
\end{cases} \qquad\text{(5)}
```

Thus $S_z$ is fixed before either remaining branch is chosen. Adding
the $z$ equations gives

```math
c'_R=(S_z-c_L+b(c'_L+c_R))\bmod2,\qquad
x=\frac{S_z-c_L-c'_R+b(c'_L+c_R)}2-\bar x. \qquad\text{(6)}
```

The difference lemma gives $`c'_L=c_R`$, with one extra choice
$`c'_L=1-c_R`$ only when $S_z=M$ and $`c_L\ne c_R`$.

If $S_z\ne M$, only one $c'_L$ is possible, and $d'_R$ may be either
bit subject to $f_R$ being a digit. If $S_z=M$, the expression
$`f_R=M+d'_R-bd_R`$ forces $`d'_R=d_R`$, and only $c'_L$ can branch.
Again the branches are mutually exclusive. This gives at most two
continuations for each surviving $h/e$ choice, hence at most four edges.

Equations (2)--(6), followed by the digit checks, are sufficient as well
as necessary: substituting the reconstructed values satisfies every
equation in (1). No carry or core digit has been omitted.

## 6. Centers, initialization, and algorithmic scope

The even-center condition remains exactly

```math
x=\bar x,\quad(c'_L,c'_R)=(c_R,c_L),\quad
(d'_L,d'_R)=(d_R,d_L),\quad e'_L=e'_R,\quad h'_L=h'_R.
```

At an odd center, put $`y=2t+e_L-be_R`$ and require
$`c_L=c_R`$, $`d_L=d_R`$, $`0\le y<b`$, and $`2y+h_L-bh_R=p`$.
The recurrence changes neither center condition nor any width constraint.
The four initialization states are
[the previously proved all-base formulas](core-base-arithmetic.md#2-four-initial-states-in-every-base).
The zero initial state has those same four states as successors, proving
sharpness for every base.

The implementation performs a constant number of exact integer operations
per state, independently of the base; this is not a constant bit-complexity
claim. A full graph has at most $256b^2$ states and $1024b^2$ edges.
Breadth-first search proves absence at **all core widths** only after the
reachable graph closes. An accepting path can stop the search early.
Finishing its entire breadth level proves the minimum accepting core
width, since odd/even centers at depth $j$ have widths $2j+1,2j+2$.

The search has a 100000-discovered-state cap per base. Its status records
distinguish completed rejection, acceptance, and incomplete capped search.
**No cap was reached in the recorded base-2-through-2000 survey.**

## 7. Complete selection and outcomes through base 2000

Combining the [core congruence](core-base-arithmetic.md) with the
[outer restrictions](outer-quadratic-obstructions.md) leaves only
$b\equiv2\pmod{12}$. There are 167 such bases in the range. The exact
outer arithmetic criterion rejects 52 and supplies a shell in 115.
The recurrence rejects 103 of the latter at all widths and finds the
12 accepting bases listed above. It processes 132335 states in total,
including the accepting breadth levels in positive cases.

Positive-case graphs need not be closed; their stored hashes cover exactly
the processed prefix. Negative-case graphs are fully closed. No full-graph
statement is inferred from a positive search that stops at acceptance.

The smallest core widths in the six newly recorded bases are
150, 15, 12, 95, 30, and 186 respectively for
950, 1010, 1106, 1502, 1538, and 1634. Thus a small uniform width cap
would have missed most of these examples. This motivates retaining the
all-width graph method even when bounded symbolic searches remain useful.

## 8. Independent checks and reproduction

```bash
python3 scripts/search_core_return_bases.py --min-base 2 --max-base 2000 --state-cap 100000
python3 scripts/validate_extended_core_search.py
python3 scripts/certify_discovered_shell_families.py
```

The search is stored in
[`extended_core_return_search.json`](../results/extended_core_return_search.json),
and its independent audit in
[`extended_core_return_validation.json`](../results/extended_core_return_validation.json).
The audit compares all 98304 arbitrary states in bases 2 through 10 with
the older independent enumeration of all 256 next-carry assignments,
including the odd-base parity branches. An additional 417792 random and
endpoint states include bases beyond $2^{127}$.

More importantly for the classification, every processed graph prefix in
all 115 selected bases is rebuilt using that independent carry enumeration.
Deterministic graph hashes, counts, complete-graph flags, shortest accepting
widths, accepted paths, and original integer equations are checked. The
outer selection is separately replayed with the scalar predecessor map.
These are computational audits of the mathematical recurrence, not a
formal theorem-prover development or a classification of other return maps.
