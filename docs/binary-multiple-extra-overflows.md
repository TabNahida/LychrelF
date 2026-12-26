# Binary pulse languages with unbounded spacings and pulse counts

**English** · [简体中文](binary-multiple-extra-overflows.zh-CN.md) · [Topic index](topics.md)

## 1. New conclusions

Group binary reverse-and-add steps into pairs starting with an even low
digit. The second step must overflow. Write

```math
A=01,\qquad D=11,
```

where the letters specify overflow bits, not numeral digits. A $D$ pair
contains one optional overflow in addition to the compulsory one.

**Theorem 1: isolated pulses.** Suppose an infinite positive binary
reverse-and-add trajectory eventually has no consecutive $D$ pairs.
If it has infinitely many $D$ pairs, write its tail as

```math
D A^{k_0}D A^{k_1}D A^{k_2}\cdots,\qquad k_i\ge1.
```

Then $k_i\to\infty$. In particular, no such nonalternating overflow
schedule can be eventually periodic, regardless of its period or how
many $D$ pairs a period contains. Its numeral length nevertheless has
asymptotic growth rate one binary digit per two additions.

The theorem does not assert that a trajectory with increasingly separated
isolated pulses exists. It gives a necessary condition if one exists.

**Theorem 2: double clusters.** An infinite positive binary trajectory
cannot eventually have infinitely many maximal $D$ runs all of length
two. More precisely, no tail can have the form

```math
D^2 A^{k_0}D^2 A^{k_1}D^2 A^{k_2}\cdots,\qquad k_i\ge1.
```

The gap sequence may be nonperiodic and unbounded. This exclusion is
stronger than an exclusion for any particular repeated word.

**Corollary: every two-pulse word.** For every pair of integers $k,l\ge0$,
the overflow schedule

```math
D A^kD A^l\quad\text{repeated forever}\qquad\text{(1)}
```

is impossible. This includes all digit return periods sharing that
overflow schedule. If $`k,l>0`$, use Theorem 1. If exactly one is zero,
rotate (1) to $D^2 A^j$ and use Theorem 2. If both are zero, the local
identity $D^3=\varnothing$ at width three excludes an all-overflow tail.

The same periodic exclusions apply to returning families with stabilized
exterior digits. No exact digit-period filter occurs in the proof.

## 2. From a fixed word to a complete language

At width $m$, put $B=2^m$. As in the
[single-extra theorem](binary-single-extra-overflow.md), a state $(X,Y)$
satisfies $`0\le X<B`$ and $`B/2\le Y<B`$. Reversal uses exactly $m$ bits.
For either free high carry $`h\in\{0,1\}`$, compute

```math
U=X+R_m(Y),\quad V=Y+R_m(X)+h,
```
```math
X'=U\bmod B,\quad \delta=[V\ge B],\quad
Y'=\lfloor V/2^\delta\rfloor.\qquad\text{(2)}
```

The even-low states form a finite space of size $B^2/4$. Compose the
exact steps (2) to obtain relations $A$ and $D$ on this space. Define

```math
A^+=\bigcup_{k\ge1}A^k,\qquad L_r=D^rA^+.\qquad\text{(3)}
```

A source-to-target edge of $L_r$ means that **some positive finite gap**
works. Edges in one cycle may use different gaps. Thus $L_r$ admits
arbitrary gap sequences and arbitrary macro cycle lengths.

The infinite union in (3) is evaluated exactly by finite reachability.
For a source $s$, first compute the complete set $F=D^r(s)$. Start with
$C_0=A(F)$ and iterate

```math
C_{j+1}=C_j\cup A(C_j).\qquad\text{(4)}
```

Because the state space is finite, this increasing sequence stabilizes.
Induction gives $`C_j=\bigcup_{i=1}^{j+1}A^i(F)`$; at stabilization the
set is closed under $A$ and contains every positive power. Consequently
its final value is exactly $D^rA^+(s)$. There is no bound on the gap
length and no heuristic stopping criterion. An $A$ cycle is handled by
the same closure.

An actual trajectory eventually has disjoint exterior blocks of any
fixed width. The unspecified middle supplies a carry allowed by (2).
Its successive cluster starts therefore form an infinite path in $L_r$.
Any infinite path in a finite graph eventually lies in a strongly
connected component containing a cycle. This observation lets a finite
language calculation constrain an arbitrary infinite digit trajectory.

## 3. Complete recurrent lifting across widths

Start at width three with all sixteen even-low states. At each width
retain all vertices on any directed cycle of $L_r$.
If the retained width-$`m`$ vertices are known, generate every extension

```math
\widetilde X=X+a2^m,\qquad \widetilde Y=2Y+z,
\qquad a,z\in\{0,1\}.\qquad\text{(5)}
```

Compute each candidate's full reachability closure (4) in the entire
width-$`(m+1)`$ state space, then retain macro edges whose targets are
also candidates. Intermediate $A$ or $D$ states are never restricted to
pulse candidates. Finally recompute the complete recurrent part.

This loses no cycle. A width-$`(m+1)`$ local step projects to a valid
width-$`m`$ step, with high carry

```math
\widehat h=\lfloor(a+z+h)/2\rfloor.
```

A macro edge projects to a macro edge with the same run and the same
positive gap. A macro cycle therefore projects to a closed walk, all
of whose vertices are cyclic. Its vertices appear among (5), and the
complete closure regenerates each of its edges.

The same induction applies to arbitrary infinite paths: at each lower
width their tails lie in a recurrent component, so sufficiently late
higher-width pulse vertices are among the candidates. The threshold may
depend on the width, which is sufficient for the later compactness
argument.

The resulting exact counts are small:

| Width | $L_1$ candidates | $L_1$ edges | $L_1$ cyclic vertices | $L_2$ candidates | $L_2$ edges | $L_2$ cyclic vertices |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 16 | 54 | 4 | 16 | 31 | 4 |
| 4 | 16 | 40 | 6 | 16 | 57 | 4 |
| 5 | 24 | 53 | 5 | 16 | 32 | 2 |
| 6 | 20 | 27 | 3 | 8 | 8 | 1 |
| 7 | 12 | 7 | 1 | 4 | 0 | 0 |

At width seven the unique $L_1$ cyclic vertex is

```math
S_7=(122,95).\qquad\text{(6)}
```

The empty $L_2$ graph proves Theorem 2 immediately. Its last nonempty
width-six recurrent set is the singleton $(62,52)$.

For a positive control, the purely alternating relation $A^+$ has
$2,3,3,3,3$ cyclic vertices at widths three through seven. Thus the
method preserves genuine alternating behavior. At width six, the $L_1$
graph retains the two-cycle

```math
(46,59)\longrightarrow(54,58)\longrightarrow(46,59),
```

as well as $(58,47)$'s self-loop. Keeping only fixed points would be
incorrect and would lose the all-digit-period conclusion.

## 4. The analytic step: every isolated pulse prefix is forced

The finite language calculation is only the starting point for Theorem 1.
For all $m\ge3$, define

```math
S_m=(2^m-6,\ 3\cdot2^{m-2}-1).\qquad\text{(7)}
```

Two all-width carry facts were proved in Sections 3--4 of the
[single-extra proof](binary-single-extra-overflow.md):

1. Immediately after a step from odd low digit,
   $Y+R_m(X)\ge3B/4-1$.
2. The four extensions of $S_{m-1}$ are
   $T_{a,z}=((1+a)B/2-6,3B/4-2+z)$.
   Every `01` predecessor of any extension other than $`T_{1,1}=S_m`$
   has $Y+R_m(X)=3B/4-2$.

Suppose every sufficiently late isolated pulse has prefix $S_{m-1}$.
The last pair before the next pulse is $A$, since every gap is positive.
The step immediately before that pair is a compulsory overflow from an
odd low digit, whether the gap contains one $A$ or many. The first carry
fact applies to the input of the last $A$; the second excludes all three
bad extensions. Hence every sufficiently late pulse has prefix $S_m$.

Starting from (6), induction proves (7) at every fixed width $m\ge7$.
The key point is that the argument does not depend on the gap length,
the number of pulses, or periodicity of their sequence.

## 5. Why each fixed isolated-pulse gap can occur only finitely often

The coherent endpoint-inward words specified by (7), as 2-adic integers,
are

```math
x=-6,\qquad z=-3.\qquad\text{(8)}
```

Both have eventually-one tails. For these tails, a deep high-column pair
sum is two, forcing the high carry to be one. Thus their subsequent
exterior evolution is uniquely determined: there is no unresolved
infinite carry tail. Low addition is $x'=x+z$.

The exact evolution, established by digit values in Section 7 of the
single-extra proof, is

```math
(-6,-3)\xrightarrow{D}(-24,-3),
```
```math
(-3\cdot2^s,-3)\xrightarrow{A}(-3\cdot2^{s+1},-3)
\qquad(s\ge3).\qquad\text{(9)}
```

Consequently a segment $DA^k$ from (8) ends with low word

```math
-3\cdot2^{k+3}\equiv0\pmod4,
```

whereas the next pulse requires $-6\equiv2\pmod4$.

Now fix any finite $k\ge1$ and suppose infinitely many pulse gaps have
that length. Take increasingly late corresponding $DA^k$ segments.
For each fixed width, Section 4 eventually fixes both endpoint prefixes
to (7). The segment has the fixed finite number $2k+2$ of steps.
A diagonal subsequence of its finite digit and carry choices therefore
gives a coherent infinite exterior segment whose endpoints both satisfy
(8). Every column equation survives the limit. Uniqueness of (9) gives
the displayed mod-four contradiction.

Thus each fixed positive gap occurs only finitely often. For every
finite $K$, there are only finitely many gaps in $`\{1,\ldots,K\}`$,
so $k_i\to\infty$. This proves Theorem 1 without assuming that one
finite numeral simultaneously has all prefixes (7).

It also proves the growth-rate statement. If $P$ pairs contain $d(P)$
optional overflows, their length increase is exactly $P+d(P)$. Diverging
positive gaps imply $d(P)/P\to0$; finitely many optional overflows give
the same limit. Therefore, for numeral length $\ell_t$ after $t$
additions,

```math
\lim_{t\to\infty}\frac{\ell_t}{t}=\frac12.\qquad\text{(10)}
```

For a returning family, take the coherent limit along the family
parameter instead. Its finite repeating pulse sequence gives endpoint
prefixes (7) and a fixed finite segment, yielding the same contradiction.

## 6. A restriction on every remaining periodic candidate

The complete width-three relation has $D^3=\varnothing$. The independent
validator checks every one of its sixteen even-low sources. Thus a
sufficiently late trajectory cannot contain three consecutive $D$ pairs.

If an eventually periodic overflow word is nonalternating, its optional
overflow sequence must therefore contain **both singleton runs $D$ and
double runs $D^2$**. A sequence containing only singleton runs is excluded
by Theorem 1; a sequence containing only double runs is excluded by
Theorem 2; an all-$`D`$ sequence is excluded by $D^3=\varnothing$.
This necessary condition permits arbitrarily large periods but requires
at least three optional overflows per repeating pair word.

It does not complete the unrestricted binary periodic-overflow theorem:
mixed singleton and double runs remain the next unresolved class.

## 7. Why simply combining the two pulse languages fails

A natural next attempt is to take the union

```math
L_1\cup L_2=DA^+\cup D^2A^+.
```

The separate restrictions do not imply that its recurrent part is empty
or has the single forced vertex (6). There is a concrete width-seven
cycle

```math
(2,111)\xrightarrow{D^2A^4}(6,98)
\xrightarrow{DA}(2,111).\qquad\text{(11)}
```

One incoming-high-carry sequence along its sixteen individual steps is
`0000100010100010`. The certificate stores every intermediate state,
overflow, and carry; the independent validator checks each by (2).
This is a formal local cycle only. It does not assert a compatible middle
at all widths or an actual infinite reverse-and-add trajectory.

Indeed its cyclic overflow word has canonical rotation
`0101010111011111`. The previously certified fixed-schedule calculation
in [binary periodic overflow](binary-periodic-overflow-schedules.md)
excludes that word at width 27. Thus the obstruction is to transferring
the width-seven argument unchanged to a mixed language, not to the
underlying conjecture.

Treating each arbitrary gap as only a short fixed list of powers would
also be insufficient at width seven: starting at $S_7$, a $DA^k$
return first appears at $k=4$. The complete closure (4), rather than a
fixed gap cutoff, is what makes the present language statements valid.

The result here advances the schedule-complexity parameter in two ways:
arbitrarily many isolated pulses and arbitrarily many double clusters
are handled separately. The remaining mixed language will require an
additional state-dependent carry argument or a stronger common invariant.

## 8. Certificates, independent checks, and reproduction

The certificate saves all candidate states, every complete positive-gap
reachable set, every macro edge, the SCC partition, and a strict rank
between distinct SCCs. Its generator uses the existing exact block
transition implementation and work-queue reachability. The validator
imports no package implementation: it recomputes arithmetic with
positional digit sums, reachability by the monotone fixed-point iteration
(4), and recurrence by full boolean transitive closure. It reconstructs
every lift independently and checks the mixed-cycle witness separately.

The two theorem languages together require 148 candidate states and
309 macro edges over their complete lifted layers; 1,368 reachable-state
entries are independently checked. The alternating control adds 60
candidates, 186 macro edges, and 562 reachable-state entries. These are
finite proof certificates for unbounded gap languages, not a finite
survey of gap lengths.

```bash
python3 scripts/certify_binary_multi_extra_overflow.py
python3 scripts/validate_binary_multi_extra_overflow.py
python3 -m unittest tests.test_binary_multi_extra_overflow
```

The four tests cover the independent audit, preservation of a genuine
longer macro cycle, a return needing more than three ordinary pairs, and
rejection of corrupted arithmetic witnesses, reachable sets, macro edges,
and recurrent sets. The analytic induction and compactness argument are
recorded above; the finite certificate supplies their width-seven premise.
No claim about base ten follows from these binary restrictions.
