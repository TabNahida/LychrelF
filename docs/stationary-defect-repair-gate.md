# Exact repair of the first stationary-prefix defect

**English** · [简体中文](stationary-defect-repair-gate.zh-CN.md) · [Topic index](topics.md)

This continuation proves an exact local repair criterion for every
stationary-positive odd base. It explains the previously frozen five-pair
transients and gives a phase-sensitive obstruction to prefix growth. It
does not prove nonentry at the short-kernel return horizons.

The prerequisites are the root-state classification in
[auxiliary-stationary-rays.md](auxiliary-stationary-rays.md), the exact
spatial summary and last-pair retention lemma in
[center-carry-summary.md](center-carry-summary.md), and the finite summary
algebra in [inner-carry-summary-monoid.md](inner-carry-summary-monoid.md). All widths
below are retained widths, all words are low-first, and all source pairs
are genuine disjoint radial pairs.

## The theorem

Let $b=2m+1$ be a stationary-positive odd base, and let $S$ be its
periodic root word. At cut $k\geq0$, write the stationary raw state as

```math
q_k=(a,d,e,f,p),\qquad e=1-a,\quad f=1-d,
```

and write $`D_*`$ for the high first carry in $q_{k+1}$. Root indices
are periodic. Suppose a finite source has its first $k$ pairs equal to

```math
S_0,\ldots,S_{k-1},
```

followed by an existing first defective pair $x\ne S_k$. Let $I$ be
the retained interior **after** this defective pair. Its six-bit summary
is

```math
\Phi(I)=(\epsilon_0,\eta_{00},\eta_{01},
          \epsilon_1,\eta_{10},\eta_{11}).
```

Then $Q$ is defined and its first $k+1$ pairs equal $S$ if and
only if all three conditions hold:

1. For $`k>0`$, the preceding stationary second sum is not $b-1$.
2. $x=S_k+(2d-1)m$.
3. $`\epsilon_d(I)=D_*`$.

The first condition is vacuous at the root $k=0$. No second-carry
condition on $I$ is needed. In particular, repaired pairs never have

```math
x=b-1\quad\text{or}\quad U=b-1,
```

where $U$ is the actual second-addition input sum at the defect.
The actual high second carry at the cut flips from $f=1-d$ to $d$.

This criterion concerns **the existing first defect**. It determines
whether the matching prefix grows, but it does not determine how far it
grows, the next defect value, or the next interior summary. The temporal
nonclosure examples in
[valthree-carry-summary-collisions.md](valthree-carry-summary-collisions.md)
remain valid.

## Root facts used in the proof

Every root state is one of

| Class | $(a,d,e,f)$ | Pending range |
|---|---|---|
| A | $(0,0,1,1)$ | $0\leq p\leq m$ |
| B | $(0,1,1,0)$ | $m\leq p\leq b-1$ |
| C | $(1,0,0,1)$ | $0\leq p\leq m$ |
| D | $(1,1,0,0)$ | $m\leq p\leq b-1$ |

The stationary next low first carry is $d$, and

```math
S_k=b(1+d)-p-1-D_*.
\qquad\text{(1)}
```

The root never visits $C(0)$ or $B(b-1)$: their modular coordinates
are $1$ and $-1$, so reaching either from the root coordinate

```math
(2b+7+5)/2\pmod{2b+7}
```

would put $5$ in the signed powers of $2$, contrary to stationary
positivity. Moreover, $A(0)$ has $`D_*=1`$, and $D(b-1)$ has

```math
D_*=0.
```

Those two states occur immediately after the critical states $A(m)$
and $D(m)$, respectively. These facts include the base-five root;
there is no large-base qualification.

Consequently the stationary pair and second sum $`U_*`$ obey

```math
\begin{array}{c|c|c}
 & S_k & U_*\\ \hline
d=0 & m\leq S_k\leq b-2 & b-1\leq U_*\leq2b-3\\
d=1 & b\leq S_k\leq3m & 1\leq U_*\leq b-1.
\end{array}
\qquad\text{(2)}
```

Here $`U_*=2S_k+a+D_*-2bd`$. The only excluded extreme values in
(2) are supplied by $C(0)$ and $B(b-1)$. In particular, no root
pair equals $b-1$.

## Exact local equations, including the pending digit

First assume the existing $k$ pairs are retained, as any repair must
require. The retention lemma fixes the actual high first carry at the
cut to $d$. The low incoming carries are $a,e$. Denote the actual
high second carry by $h$. The actual raw state is

```math
(a,d,e,h,p+h-f),
\qquad\text{(3)}
```

not necessarily the stationary raw state. To see (3), the first
addition agrees along the retained exterior. In the last exterior
column, changing its inner second carry from $f$ to $h$ changes
its high output digit by $h-f$. Its outer carry is fixed unless the
stationary second sum is $b-1$; in that exceptional case retention
itself forces $h=f$. At $k=0$, the stationary pending digit and
carry are $p=f=1$, while the actual pending digit is $h$, again
giving (3).

For the defective pair define

```math
\begin{aligned}
\gamma&=\lfloor(x+a)/b\rfloor,&
D&=\epsilon_\gamma(I),\\
u&=x+a-b\gamma,&v&=x+D-bd,\\
U&=u+v,&E&=\lfloor(U+e)/b\rfloor,\\
F&=\eta_{\gamma E}(I),&h&=\lfloor(U+F)/b\rfloor.
\end{aligned}
```

The repaired output pair $Y$ is

```math
Y=U+e-bE+p+h-f.
```

Subtracting the stationary relation gives the exact equation

```math
Y-S_k=2(x-S_k)+(D-D_*)+(h-f)
      -b(\gamma+E-1).
\qquad\text{(4)}
```

These equations use the summary of $I$ after the defect. Substituting
the summary of the center that **includes** the defect would be wrong.

### Nonneutral columns

If $x\ne b-1$, the actual high first carry $d$ forces

```math
\gamma=d.
```

Indeed, all pairs below $b-1$ have both first carries zero and all
pairs above $b-1$ have both first carries one. If also $U\ne b-1$,
then $h=E$. Setting $Y=S_k$ in (4) yields

```math
2(x-S_k)+(D-D_*)=(b-1)(E-f).
\qquad\text{(5)}
```

The right side is even, so $`D=D_*`$. Since $x\ne S_k$, equation
(5) forces $E=1-f=d$ and

```math
x-S_k=(2d-1)m.
```

Thus the high second carry flips to $h=d$. If the previous phase is
critical, retention demands $h=f=1-d$, a contradiction.

On retaining nonneutral steps, even when repair fails, the same algebra
also gives the useful driven-doubling congruence

```math
Y-S_k\equiv2(x-S_k)+(D-D_*)\pmod{b-1}.
\qquad\text{(6)}
```

The $Y$ here is the output at the **same column**, not the new first
defect after a successful repair. The input bit $D$ still depends on
the actual tail; (6) is not a closed temporal recurrence.

### First-neutral source pair: $x=b-1$

Here the actual high first carry requires $D=d$, while

```math
\gamma=a,\qquad U=(b-1)(2-a-d).
```

Substitution into the unreduced output equation gives the complete
list of necessary conditions:

| Class | Necessary condition for $Y=S_k$ | Why impossible on the root |
|---|---|---|
| A | $`p=0,\ D_*=0`$ | $A(0)$ has $`D_*=1`$ |
| B | $`p=b-1,\ F+D_*=1`$ | $B(b-1)$ is absent |
| C | $`p=0,\ F+D_*=1`$ | $C(0)$ is absent |
| D | $`p=b-1,\ D_*=1`$ | $D(b-1)$ has $`D_*=0`$ |

This rules out every first-neutral repair, including cases that would
also be second-neutral.

### Second-neutral actual sum: $`U=b-1,\ x\ne b-1`$

Now $\gamma=d$, and parity in

```math
2x+a+D-2bd=b-1
```

forces $D=a$. Thus $E=e=1-a$ and $h=F$. Parity in the repair
equation forces $`F=1-D_*`$, after which

```math
x=m+bd-a,\qquad x-S_k=m(d-a)-a+D_*.
\qquad\text{(7)}
```

All eight possibilities are as follows:

| Class | $`D_*`$ | Required $x-S_k$ | Consequence |
|---|---:|---:|---|
| A | 0 | 0 | No defect |
| A | 1 | 1 | $S_k=m-1$, violating (2) |
| B | 0 | $m$ | $S_k=b$, requiring absent $B(b-1)$ |
| B | 1 | $m+1$ | $S_k=b-1$, absent from the root |
| C | 0 | $-m-1$ | $S_k=b-1$, absent from the root |
| C | 1 | $-m$ | $S_k=b-2$, requiring absent $C(0)$ |
| D | 0 | $-1$ | $S_k=3m+1$, violating (2) |
| D | 1 | 0 | No defect |

Therefore no second-neutral true defect repairs. This removes a
neutral-column guard that would otherwise weaken the theorem.

### Sufficiency

Suppose the three stated conditions hold. By (2), the candidate pair is
legal and belongs to the same first-carry band:

```math
d=0:\ 0\leq x\leq m-1,\qquad
d=1:\ 3m+1\leq x\leq4m.
```

With $`D=D_*`$, its second sum is

```math
U=U_*+(2d-1)(b-1).
```

For $d=0$, this lies in $`[0,b-2]`$; for $d=1$, it lies in

```math
[b,2b-2].
```

Consequently $E=h=d$ independently of $F$. The outer prefix is
retained because its first-carry condition holds and its last phase is
noncritical. Equation (4) now gives $Y=S_k$. At $k=0$, the small
candidate pair is below $b-1$, so the first addition has no overflow
and the root case is also defined. This proves both directions.

## A temporal barrier, including an exhausted center

Let a stationary critical site be $j$, so that its second sum is

```math
U_{*,j}=b-1,
```

and put $r=j+1$. For any finite source whose exact matching prefix
length is $r$, the next matching prefix cannot exceed $r$.

If the source has a defective pair at cut $r$, this follows from the
theorem. The two possible exhausted-center cases also obey the barrier:

- At width $2r$, the next width is $2r+1$, so no new radial pair
  exists.
- At width $2r+1$, the cut state is $A(0)$ or $D(b-1)$. Put
  $a=d$ and let the middle source digit be $c$. Retaining the old
  prefix forces the first center carry to $a$, so the first center
  residue is $v=2(c-ma)$, an even integer. Retention also fixes the
  second carry. In the $A(0)$ case the newly created pair is
  $2v-2m$; in the $D(b-1)$ case it is $2v+2m$. Both are even.
  The required next stationary pair is respectively $b-2$ or $b$,
  both odd, so it cannot match.

Thus, if a trajectory begins at prefix length at most $r$, its first
crossing to a length greater than $r$ must jump from at most $r-1$
to at least $r+1$. This is an exact necessary crossing condition, not
an invariant that prevents such a crossing.

In base 515, the critical site is 13 and the forbidden repair cut is
14. The frozen interval `[1]` center from
[odd-interval-centers.md](odd-interval-centers.md) has retained widths

```math
241\longrightarrow242\longrightarrow243
```

and exact matching prefix lengths

```math
0\longrightarrow12\longrightarrow120.
```

Therefore an **actual Q image** can jump 108 pairs across the cut-14
barrier. Its first defective pair is 900, satisfying the local repair
criterion at cut 12. This refutes a universal one-pair growth bound
(and any uniform bound below 108). It does not establish unbounded
jumps. It is a long-center witness; reachability from the short kernels

```math
K_3(T),\quad K_4(T)
```

is neither checked nor asserted. Any stronger obstruction must use
additional restrictions from those short kernels.

## Frozen trajectories and reproducible controls

For base 515, the first six defect repair values are

```math
255,\ 776,\ 247,\ 791,\ 217,\ 851.
```

The two frozen fifth-pair births have defect 217 at cut four and the
same tail summary 100100. Their raw source state is

```math
(1,0,0,0,38),
```

whereas the stationary raw state is $(1,0,0,1,39)$. Equation (3)
accounts exactly for this difference. Both births obey the repair
criterion; treating the raw source as stationary would miss them.

For $K_4(225)$, the cut-five defect evolves at source times
154 through 159 as

```math
621,648,702,811,515,436.
```

It never reaches the required value 851. At time 159 the existing
five-pair prefix fails its first-carry retention condition, and the next
prefix length is four. For $K_4(147)$, the time-162 cut-five defect is
441 and it loses that pair immediately. These are exact explanations
of these transients, not proofs about all future or horizon states.

Run:

```sh
python3 scripts/verify_stationary_defect_repair_gate.py
```

The new report is
[stationary_defect_repair_gate.json](../results/stationary_defect_repair_gate.json).
The selected bases are 5, 9, 13, 19, 49, 51, 147, and 515. They include
the base-five boundary case, both residue classes modulo four, roots
with no critical phases, and roots with one or two critical phases.
The script checks:

- 8,969,984 local cases over all 64 formal six-bit tables, including
  unrealizable tables as an additional algebra check;
- 2,239,200 of those cases with an attainable finite-center summary;
- 43,644 comparisons with the exact spatial wrapping implementation;
- 1,464 independent retained-integer controls of ordinary and neutral
  candidate columns, plus 774 middle-digit controls at the selected
  critical cuts for the exhausted-center barrier;
- all 482 frozen short-kernel steps, including all 12 prefix-growth
  events and 472 guarded doubling identities, without extending their
  trajectories;
- the existing long-center two-map witness by independent integer Q.

The attainable repair counts are respectively

```math
42,24,31,23,34,266,327,953.
```

Every repair record is retained, with a compact-JSON SHA-256 digest for
each base. Source-file hashes bind the new script and frozen inputs.
The finite controls check the implementation; the algebraic argument
above supplies the all-base statement. No horizon nonentry theorem,
termination theorem, or ordinary Lychrel-number construction is claimed.
