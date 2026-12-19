# Variable binary return gaps: exact closure and a projection barrier

## 1. Conclusions and scope

The [fixed-return obstruction](binary-middle-recurrence.md) excludes
more than 29 consecutive copies of one prescribed width-seven return.
This note allows its waiting segment to vary independently at every
return. The exact carry-labelled family is

\[
W_7(k)=\operatorname{return\_walk}(7,k),\qquad k\ge0,
\]

with overflow-pair word `DADADD A^(6+k)`. Its 20-step prefix reaches
`K_7=(0,95)`. Each optional two-step loop stays at `K_7`; a distinct
two-step reset reaches `J_7=(0,96)`, and a two-step recovery returns
to `S_7=(6,96)`.

The main result is an exact limitation of a natural proof method:

**Projection-barrier theorem.** At every inward boundary width
`r >= 1`, the arbitrary-gap middle-boundary relation has a formal
self-loop at `(u,v)=(0,0)`. Every `k >= 2r` is accepted by that
self-loop. It survives every cycle-preserving recurrent lift from
smaller widths.

Consequently this finite-boundary relaxation can never yield an empty
arbitrary-gap recurrent graph, even if all its closures and future
lifts could be completed. The theorem is not a statement that a finite
middle can realize those loops. In particular it does not contradict
the actual-middle fixed-return obstruction, and it supplies neither
an infinite compatible integer trajectory nor a Lychrel construction.

Additional results are an exact formula for the actual middle's
choice between a waiting loop and reset, complete arbitrary-gap
graphs through inward width eight, and exact gap acceptance in
the finite zero-boundary models through width twelve. The next
requested closures hit the existing 1,000-state cap. No partial
closure is interpreted as an exclusion or as a completed spectrum.

## 2. The actual middle decides whether the waiting loop ends

The following identity applies at every exterior width `w >= 3`,
not only seven. Put `B=2^w`, `C=2^m`, and consider exterior

\[
K_w=(0,3B/4-1)
\]

around an actual finite middle `M` of specified width `m`. Fixed-width
reversal is denoted by `R_m`, including `R_0(0)=0`.

The first raw step has low carry zero. To follow the prescribed
path from `K_w` to `(B-3,3B/4)`, the middle must satisfy

\[
M+R_m(M)\ge C.                                           \tag{1}
\]

Otherwise the first high carry is zero and the trajectory leaves
the prescribed path immediately. If (1) holds, define

\[
U=M+R_m(M)-C,\qquad V=U+R_m(U)+1.                        \tag{2}
\]

There is no overflow on the first step, so `U` still has width `m`.
The second step has low carry one and always overflows. Its high
sum is `3B/2-1+h`, with `h=floor(V/C)`. Thus exactly one of the
following two cases occurs:

\[
\begin{array}{c|c|c|c}
\text{condition}&\text{exterior after the pair}&M'&m'\\ \hline
V<C&K_w&C+V&m+1\\
V\ge C&J_w=(0,3B/4)&V-C&m+1.
\end{array}                                               \tag{3}
\]

For the loop, the high sum has last bit one, which becomes the new
leading middle bit. For the reset it has last bit zero, and that
zero must be retained. The bounds `0 <= U < C` and `1 <= V < 2C`
justify both cases and ensure that `h` is a bit. With an empty
middle, (1) fails, so (2) need not be applied.

This is an exact deterministic branch rule for the actual finite
middle. It is uniform in `w` because

```text
R_w(3B/4-1)=B-3,  R_w(B-3)=3B/4-1,
R_w(3B/4)=3.
```

For example, middle `1` of width one performs one loop and becomes
`11` of width two. The next pair resets and leaves middle `000` of
width three. This example only treats the two pairs at `K`; it does
not establish a preceding full return or nonpalindromicity.

The following recovery from `J_w` is a separate compatibility
requirement. Equation (3) does not assert that every reset completes
the full return. Repeatedly choosing an arbitrary carry in place
of this evolving `M` would discard the deterministic restriction
we ultimately need to understand.

## 3. Exact arbitrary-gap closure in the boundary relaxation

Retain the low and high `r` bits of the middle as `(u,v)`, with
`m >= 2r`. Let `K=2^r`. For prescribed low carry `alpha`, high
carry `h`, overflow `delta`, and inserted bit `e`, the necessary
relation from the previous package is

\[
u'=(u+R_r(v)+\alpha)\bmod K,
\]
\[
s=v+R_r(u)+q,\quad q\in\{0,1\},\quad
\lfloor s/K\rfloor=h,
\]
\[
v'=\begin{cases}
s-hK,&\delta=0,\\
eK/2+\lfloor(s-hK)/2\rfloor,&\delta=1.
\end{cases}                                               \tag{4}
\]

This follows by taking the two retained end blocks of the exact
middle addition. The unknown central part contributes `q`.
Every actual step satisfies (4), but not every choice of successive
`q` values is supplied by one actual evolving middle.

Write `P_r` for the first 20 raw steps of `W_7(0)`, `Q_r` for
its last four steps, and `L_r` for the optional loop at `K_7`.
The loop's two controls are exactly

```text
(alpha,h,delta,e) = (0,1,0,0), (1,0,1,1).
```

The reset starts with the same first control but uses `(1,1,1,0)`
as its second control. The recovery uses `(0,0,0,0),(0,0,1,0)`.
Thus the complete variable return relation is

\[
\mathcal T_r=Q_r\circ L_r^*\circ P_r,
\qquad L_r^*=\bigcup_{k\ge0}L_r^k.                        \tag{5}
\]

The orientation in (5) is ordinary function-composition notation:
apply `P`, then the loops, then `Q`. No fixed upper gap is substituted
for the star. For a prefix image `F`, start `C_0=F` and repeatedly
adjoin every loop successor until no new state appears. Since there
are only `2^(2r)` states, this terminates without a resource cap.
Induction gives `C_j=union_(0<=k<=j) L_r^k(F)`. A fixed point is
closed under every future loop, proving exactness of (5). The zero
loop case is explicitly included.

This closure concerns every finite gap. An infinite execution of
`L_r` without a later reset does not become a return edge merely
because the closure calculation visits a cyclic loop state.

## 4. Complete finite lifts and their recorded cap

At width zero use one vertex with its loop. Extend each retained
width-`r-1` vertex by all four choices

\[
(u+a2^{r-1},2v+z),\qquad a,z\in\{0,1\}.
\]

Compute the complete relation (5) for each candidate source. Keep
candidate-to-candidate edges whose projection is a retained macro
edge at the previous width, then retain all internal SCC edges.
Intermediate prefix, loop, and suffix states are unrestricted.

Projection preserves the exact gap length and the original
width-seven carry controls. A higher-width return cycle projects
to a lower-width closed walk; each projected edge is internal to
an SCC. This proves that the lifting never removes a possible
recurrent actual path. It does not turn an accepted formal edge
into an actual integer return.

The completed layers are:

| Inward width | Candidates | Macro edges | Retained vertices | Evaluated loop-source states |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 4 | 2 | 1 | 2 |
| 2 | 4 | 16 | 4 | 6 |
| 3 | 16 | 84 | 7 | 18 |
| 4 | 28 | 405 | 15 | 50 |
| 5 | 60 | 1,152 | 24 | 118 |
| 6 | 96 | 3,190 | 39 | 223 |
| 7 | 156 | 7,427 | 59 | 425 |
| 8 | 236 | 14,251 | 70 | 747 |

The run requests maximum inward width twelve, with 1,000 candidates
and 1,000 distinct evaluated loop-source states per layer. Width
nine has 280 candidates, but its closure requires more than 1,000
loop-source states. It stops at the declared cap and discards the
partial layer. It does not claim a complete width-nine graph.
Neither cap is increased.

At every completed layer the state `(0,0)` has a retained self-loop.
The next section proves why these loops persist at all widths,
independently of this finite computation and its cap.

## 5. An exact all-width projection identity

Let `W_w(j)=return_walk(w,j)` be the frozen all-width construction,
where `w >= 7` and `j >= 0`. It follows the positive shadow for
`4w-8` additions, waits for `j` additional ordinary pairs at `K_w`,
then resets and recovers to `S_w`.

**Projection identity.** Including every high carry label,

\[
\boxed{\pi_7(W_w(j))=W_7\bigl(2(w-7)+j\bigr).}            \tag{6}
\]

Here a full width-`w` step with source `(X,Y)` and incoming high
carry `q` projects to width seven by

\[
(X\bmod128,\lfloor Y/2^{w-7}\rfloor),\qquad
\widehat q=
\left\lfloor
\frac{Y\bmod2^{w-7}+R_{w-7}(\lfloor X/128\rfloor)+q}
{2^{w-7}}
\right\rfloor.                                           \tag{7}
\]

The first 20 projected steps in (6) agree by construction. The
shadow is then at `V_8`, in the notation of the frozen
[positive-shadow recurrence](binary-zero-buffer-barrier.md).
That theorem gives

\[
U_s\xrightarrow{01}(P_s,Q_s)\text{ internally}\to V_s,
\qquad
V_s\xrightarrow{01}(R_s,S_s)\text{ internally}\to U_{s+1},
\]

where the two coordinates are low and high **radial** integers.
More explicitly, each displayed intermediate pair is the state
after the first raw addition; the second reaches the indicated
`U` or `V`. The polynomial formulas are

\[
\begin{aligned}
Z_s&=3\,2^s-3,&
U_s&=(3\,2^{2s-2}-3\,2^{s-2},Z_s),\\
V_s&=(3\,2^{2s-1}-3\,2^{s-1},Z_s),\\
P_s&=3\,2^{2s-2}+9\,2^{s-2}-3,&
Q_s&=3\,2^{2s-2}-15\,2^{s-2}+3,\\
R_s&=3\,2^{2s-1}+3\,2^{s-1}-3,&
S_s&=3\,2^{2s-1}-3\,2^s+3.
\end{aligned}                                             \tag{8}
\]

All nonconstant terms are divisible by 128 for the following
domains. Thus their residues are proved by divisibility, not by
sampling larger indices:

| Expression | Domain | Residue modulo 128 |
| --- | --- | ---: |
| Low coordinate of `U_s` | `s >= 9` | 0 |
| Low coordinate of `V_s` | `s >= 8` | 0 |
| `Z_s` | `s >= 7` | 125 |
| `P_s,Q_s` | `s >= 9` | 125, 3 |
| `R_s,S_s` | `s >= 8` | 125, 3 |

Since `R_7(125)=95` and `R_7(3)=96`, every shadow pair from
`V_8` onwards projects to

```text
(0,95) -> (125,96) -> (0,95).
```

The first high carry must be one to change high block 95 to 96.
The second must be zero, because its high sum is `191+h` and its
halved output is 95. Hence the projected controls are exactly the
prescribed waiting loop, including carries, rather than merely
the same overflow word.

The shadow prefix lengths differ by `4(w-7)` raw additions, or
`2(w-7)` waiting pairs. The optional `j` loops at `K_w` project to
the same width-seven loops. The reset projects to

```text
(0,95) -> (125,96) -> (0,96),
```

with carries `(1,1)`, and recovery projects to

```text
(0,96) -> (3,96) -> (6,96),
```

with carries `(0,0)`. For the last recovery carry, visible halved
high blocks alone would not distinguish zero and one. Equation
(7) does: the added inward low and high blocks and the original
carry are all zero. This completes the proof of (6).

## 6. Why the variable-gap lift cannot become empty

Set `w=7+r`. At `S_w=(6,3*2^(w-2))`, the extra inward blocks
beyond the original seven columns are exactly `(u,v)=(0,0)`.
The finite local walk `W_w(j)` returns to `S_w`. By (6), its
width-seven projected word is `W_7(2r+j)`, with every prescribed
carry correct. Its added `r` columns therefore form a path in
(4) that starts and ends at `(0,0)` and uses `k=2r+j` loops.
This proves the self-loop assertion for every `k >= 2r`.

At the preceding inward width, the same path projects to another
self-loop with the same `k`. A self-loop is internal to an SCC,
so induction shows that every stage of the recurrent lift retains
the zero-state self-loop. This argument applies even at widths
whose entire graph is too large to compute.

The quantifiers are important. For each finite width one may choose
a longer return and central carry sequence. The theorem does not
choose one finite middle whose deterministic evolution supplies all
those carry sequences. Along the explicit choice `k=2r`, the first
reset time is `20+2k=20+4r`, which tends to infinity. On every
fixed finite time interval, these walks agree with the positive
shadow; their pointwise limit performs the initial prefix and then
waits forever. It never completes the next reset. Nonempty finite
return graphs are therefore not an existence proof for infinitely
many completed compatible returns.

This is stronger than observing that the current capped graph
survives: it proves that this particular relaxation will always
survive. It remains compatible with the possibility of an actual
all-gap obstruction requiring constraints that couple the retained
boundary blocks through one finite evolving center.

## 7. Finite-width zero-state gap spectra and their limits

For the zero source, the implementation also records the exact
sets `F_k=L_r^k(P_r({(0,0)}))`. Once two such sets are equal, all
subsequent sets repeat with that period. The suffix test
`(0,0) in Q_r(F_k)` therefore determines the entire gap language
of this **fixed finite-width relaxation**.

The completed finite-width computations are:

| Inward width r | Reachable loop-source states | First accepted k | Subset preperiod | Subset period |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 0 | 0 | 1 |
| 2 | 6 | 0 | 2 | 1 |
| 3 | 17 | 0 | 4 | 1 |
| 4 | 44 | 0 | 6 | 1 |
| 5 | 98 | 0 | 8 | 1 |
| 6 | 172 | 0 | 10 | 1 |
| 7 | 282 | 0 | 12 | 1 |
| 8 | 366 | 1 | 14 | 1 |
| 9 | 474 | 1 | 16 | 1 |
| 10 | 623 | 1 | 18 | 1 |
| 11 | 704 | 3 | 20 | 1 |
| 12 | 896 | 5 | 22 | 1 |

For each row, every integer `k` from the first accepted value
onwards is accepted, and no smaller `k` is accepted. This is
proved for those finite graphs by the saved repeating subset,
not inferred from testing a large finite gap range. It remains
a bounded-width finding and is not a formula for all inward
widths or for actual middle realizability.

The separate zero-source closure at `r=13` requires more than
1,000 loop-source states and stops at that cap. Its full spectrum
is unresolved in this package. An earlier bounded-gap probe found
acceptance at `k=7,...,28` and no smaller value in that tested
range; this is only a historical finite observation, not the
closed width-13 language. The first 12 rows do not justify
extrapolating a putative threshold `2r-19` from the last few entries.

The old fixed-gap result and the new table also illustrate why
careful scope is needed. A zero self-loop for `k=0` survives through
`r=7`, but fails at `r=8`; other recurrent states survive longer
before the fixed-gap relation becomes empty at `r=10`. Allowing
all gaps preserves the zero self-loop by admitting longer waits.

## 8. Failed routes, verification, and reproduction

The initially considered route was to replace one return by
`P L* Q` and seek an empty inward lift. Identity (6) refutes the
possibility of success for this relaxation at any width. Thus
raising the frontier cap would not resolve the missing actual
middle condition. No historical graph cap was raised.

The exact actual branch rule (1)--(3) supplies that missing
condition for a chosen finite middle at one waiting pair. It
does not yet give a closed invariant through the full prefix,
arbitrarily many loops, reset, and recovery. The old witnesses
showing actual finite resets, unchanged or decreasing depth, and
one complete fixed return are still valid. None is discarded by
this package.

The independent validator imports no owner package arithmetic.
It reuses the frozen independent full-block reversal checker,
embeds inward states into exterior blocks of width `7+r`, and
recomputes every transition and projected carry. It verifies all
saved loop tables, rebuilds each complete transitive closure by
stack reachability, checks every macro edge and SCC certificate,
and independently confirms that both capped runs require more
than 1,000 loop-source states. It verifies each saved subset
orbit and its first repetition before deriving any fixed-width
gap acceptance statement.

The projection identity is supported by the symbolic divisibility
table and independently reconstructed shadow walks at widths
7 through 24, 40, 64, and 128, with `j=0,1,3`: 63 controls in all.
Those finite checks audit the implementation of the all-width
proof in Section 5; they do not replace it. The exact actual-middle
branch formula is independently checked against full integer
arithmetic for every middle of widths zero through eight at
exterior widths 3, 7, and 13, totaling 1,533 cases.

Tests preserve the zero-loop case, compare closure with all
reachable finite paths on small complete state spaces, distinguish
the actual loop and reset while retaining leading zeroes, reject
missing branches and a weakened symbolic domain, and require
explicit incomplete statuses at resource caps.

```bash
python3 scripts/certify_binary_variable_returns.py
python3 scripts/validate_binary_variable_returns.py
python3 -m unittest tests.test_binary_variable_returns
```

All new files use the `binary_variable_returns` prefix. The
certificate and validation report bind the new sources and frozen
dependencies. No earlier package is modified. The principal
advance is a proved all-width obstruction to this finite-boundary
proof strategy, with exact arbitrary-gap machinery and an actual
middle branch rule that future stronger methods must preserve.
