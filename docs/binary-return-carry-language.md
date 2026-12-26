# An arbitrary-gap carry language for completed binary returns

**English** · [简体中文](binary-return-carry-language.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

The exact visible return interface of [completed returns](binary-completed-returns.md)
allows thirteen free high carries in its twenty-addition prefix and one
in its final recovery addition. This note proves that, on an **internal
return** of a sufficiently wide sequence of completed returns, thirteen
of those fourteen choices are forced. The proof allows **every finite
waiting gap**, with no gap cutoff.

Number prefix additions from zero through nineteen. The necessary
prefix carry word is

```math
0^7\,1^{10}\,h\,1\,0,\qquad h\in\{0,1\}. \qquad\text{(1)}
```

Each waiting pair has carries `(1,0)`. Reset and recovery together have
the four carries `(1,1,0,0)`. If `h=0`, at least one waiting pair is
necessary. The relaxed boundary relation allows `h=1` with any gap
`k>=0`, and `h=0` with every gap `k>=1`.

Here an internal return has both a preceding and a following completed
return in the same interface. If the initial middle width is at least
six, (1) applies to returns **2 through N-1** in a finite sequence of `N`
returns. For an arbitrary nonnegative initial width, it applies to
returns **3 through N-1**. Consequently an infinite sequence of completed
returns, if it exists, follows (1) from its third return onward (from its
second return if its initial width is at least six). No palindrome
avoidance hypothesis is needed for this necessary condition.

This is a carry restriction, not an existence theorem or an exclusion
of arbitrary-gap recurrence. Both values of `h` still induce the complete
relaxed relation on the seven recurrent boundary states below. Actual
finite middles, relaxed boundary paths, infinite waiting, and infinitely
many completed returns remain different objects.

## 2. Exact operations and the retained boundary

For a width-`m` middle `M`, let `C=2^m` and
`T=M+R_m(M)+alpha`, where reversal keeps the specified width. The exact
middle operations are:

| Operation | Domain | New middle | New width |
| --- | --- | --- | --- |
| `F_alpha` | all | `T` | `m+1` |
| `Z_alpha` | `T<C` | `T` | `m` |
| `L_alpha` | `T>=C` | `T-C` | `m` |
| `P_alpha` | `T<C` | `C+T` | `m+1` |
| `R_alpha` | `T>=C` | `T-C` | `m+1` |

The exterior width is seven, with initial/final state `S=(6,96)` and
waiting state `K=(0,95)`, listing `(low,high)` blocks. The return is

```text
PREFIX = F0 F0 Z0 F0 F0 F1 Z0 F1 F1 F1
         F1 F1 L1 F1 L1 F1 L1 F0 L1 P1
WAIT   = L0 P1
SUFFIX = L0 R1 Z0 F0
RETURN = PREFIX WAIT^k SUFFIX, k >= 0 finite.
```

It consumes `24+2k` additions and increases middle width by `16+k`.
No operation decreases middle width, so boundary disjointness, once
established, persists at every intermediate phase.
The exact interface and all visible exterior rows were proved in the
earlier completed-return package; the new validator also reconstructs
these rows from full integer trajectories.

Retain the lowest and highest three middle bits:

```math
u=M\bmod8,\qquad v=\lfloor M/2^{m-3}\rfloor.
```

For `m>=6`, these blocks are disjoint, including the case where they
touch. In the upper retained block allow the incoming carry
`q` to be either zero or one, independently at every addition. Define

```math
u'=(u+R_3(v)+\alpha)\bmod8,\qquad
s=v+R_3(u)+q,\qquad H=\lfloor s/8\rfloor. \qquad\text{(2)}
```

`H` is the high middle carry recorded in (1). The upper block update is

| Operation | Admissibility | `v'` |
| --- | --- | --- |
| `F` | all | `floor(s/2)` |
| `Z` | `H=0` | `s` |
| `L` | `H=1` | `s-8` |
| `P` | `H=0` | `4+floor(s/2)` |
| `R` | `H=1` | `floor((s-8)/2)` |

These formulas follow by taking the upper three bits of each exact
operation, with the new width in the preceding table. In particular,
the `R` row must account for the additional leading zero bit. Retaining
both choices of `q` makes (2) a **necessary relaxation** of every actual
step, even when the two blocks touch and their actual carries are
correlated. No converse realization assertion is made.

## 3. A complete finite relation for all finite gaps

There are only `8*8=64` boundary states. Compose (2) along `WAIT` to
obtain a relation `W`. Its reflexive transitive closure

```math
W^*=I\cup W\cup W^2\cup\cdots
```

is computed to exhaustion on these 64 states. Thus the full macro
relation `PREFIX ; W* ; SUFFIX` covers all finite gaps; it is not a
bounded-gap experiment. The producer uses breadth-first reachability;
the independent validator uses bitset Warshall closure.

The resulting relation is exactly `A x B`, with `|A|=24`, `|B|=9`,
and 216 edges. Write `C=A intersect B`. The sets are completely
specified by:

```text
C = {(0,0),(0,1),(4,0),(4,1),(4,3),(6,1),(6,2)}

A minus C = {(0,3),(0,7),(1,3),(2,1),(2,3),(2,5),(3,1),
             (4,2),(4,6),(4,7),(5,2),(5,3),
             (6,0),(6,4),(6,5),(7,0),(7,1)}

B minus C = {(7,3),(7,4)}.
```

**Boundary intersection lemma.** The shared endpoint of two consecutive
completed returns, both representable at inward width three, lies in
`C`: it is in `B` as a target of the first and in `A` as a source of the
second. Therefore an internal return lies in the restricted relation
`C -> C`.

The complete certificate records every labeled one-step edge, waiting
closure, and macro edge. For each prefix or suffix position, restrict
its carry to zero and then to one, and check whether any `C -> C` path
remains. This gives exactly (1) and suffix `(1,1,0,0)`. The producer
instead computes forward/backward viability masks; the independent
validator recomposes the relation once per forced carry choice.

This explains the quantifiers in Section 1. A first completed return
adds at least sixteen bits, so every return starting after it has width
at least six. In a sequence starting at arbitrary width, returns 2, 3,
and 4 are therefore representable, forcing return 3 into `C -> C`.
The same argument applies to each later internal return. The last
return of a finite sequence is not constrained by a nonexistent next
return, and this theorem makes no assertion about it.

## 4. The remaining carry and its exact relaxed gap language

Fix `h`, let `E_h` be the boundary states reached from `C` by the prefix
with carry 17 equal to `h`, and iterate the deterministic subset map

```math
E_h(0)=E_h,\qquad E_h(k+1)=W(E_h(k)). \qquad\text{(3)}
```

Gap `k` is accepted exactly when `SUFFIX(E_h(k))` meets `C`. A repeated
subset in (3) proves eventual periodicity without an iteration cutoff.
The complete subset orbits in the certificate give:

| Carry 17 | Subset preperiod | Subset period | Acceptance before first repeat | Accepted gaps |
| ---: | ---: | ---: | --- | --- |
| 0 | 3 | 1 | false, true, true, true | all `k>=1` |
| 1 | 4 | 1 | true, true, true, true, true | all `k>=0` |

For each fixed `h`, taking the union over its accepted finite gaps gives
all 49 edges of `C x C`. The statement about accepted gaps is existential
over boundary endpoints and paths at each gap; it does not claim that
every endpoint pair works at each individual gap. Neither the subset
closure nor the Cartesian relation supplies a consistent finite middle
realizing repeated returns.

## 5. Actual controls and the next fixed-gap frontier

Three full integer trajectories show that the package includes actual
nonpalindromic completed returns. Middles retain leading zeroes.

| Initial `M` | Initial `m` | Decimal seed | Gap | Carry 17 | Final `M` | Final `m` |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1260 | 14 | 201487878 | 0 | 1 | 3423744 | 30 |
| 44 | 11 | 25171462 | 1 | 0 | 8118000 | 28 |
| 16 | 10 | 12584966 | 2 | 1 | 16402680 | 28 |

The independent validator checks all 78 additions and palindrome tests
directly on these integers. In particular, gap two is actually possible;
a failure to eliminate a gap-two relaxed graph is not its only evidence.
These are single-return controls, not witnesses of indefinite reinjection.

The frozen flexible-return method already bounds consecutive gap-zero
returns by 30 and consecutive returns with gaps in `{0,1}` by 471.
The next fixed-gap probe retains **only gap two**, with the existing
candidate cap of 1000 and maximum inward width 40. Its complete layers
are:

| Inward width | Candidate states | Edges | Recurrent states retained |
| ---: | ---: | ---: | ---: |
| 1 | 4 | 12 | 3 |
| 2 | 12 | 36 | 4 |
| 3 | 16 | 84 | 7 |
| 4 | 28 | 360 | 15 |
| 5 | 60 | 976 | 22 |
| 6 | 88 | 2451 | 34 |
| 7 | 136 | 5264 | 53 |
| 8 | 212 | 9735 | 53 |
| 9 | 212 | 15183 | 99 |
| 10 | 396 | 32804 | 152 |
| 11 | 608 | 55736 | 230 |
| 12 | 920 | 89584 | 216 |
| 13 | 864 | 89202 | 292 |

Width 14 would have 1168 candidates, so the status is
`candidate_cap_incomplete`. No graph at width 14 is claimed, the cap is
not raised, and no uniform return bound follows. For each completed
layer the independent validator reconstructs full-exterior transitions,
all four inward lifts and inherited-edge projection, and finds recurrent
vertices using nonreflexive transitive closure. The certificate binds
the full ordered graph by SHA-256, not merely its counts. Surviving
relaxed recurrent vertices do not prove actual recurrence.

## 6. Other intermediate routes and why they did not close the problem

**A recovery-output language.** An actual reset middle `r`, at its
post-reset width `n`, starts with `00` and ends in `0`. Recovery is
`q=r+R_n(r)` with no overflow, followed by `t=q+R_n(q)` at output width
`n+1`. Processing paired columns of these two additions produces a
16-state automaton with four carry bits: the low and high incoming
carries for each addition. This necessary output-language filter removed
some transient candidates but did not change the recurrent sets in the
completed compared layers. All sixteen states can complete through some
unconstrained center, so center coaccessibility alone adds no restriction.
The route supplied no exclusion theorem and is not a certificate dependency.

**All-ones reset sources.** For a source `M=2^m-1`, `m>=4`, at `K`,
the first reset step has middle `2^m-2` at width `m`; its reversal is
`2^(m-1)-1`. The second step therefore resets to

```math
r=2^{m-1}-2\quad\text{at width }n=m+1.
```

Reversing at width `n` gives `R_n(r)=2^m-4`, hence

```math
q=3\cdot2^{m-1}-6,\qquad R_n(q)=q/2,\qquad
t=9(2^{m-2}-1)\quad\text{at width }m+2. \qquad\text{(4)}
```

The width-`m+1` word for `q` is `10 1^(m-4) 010`. Its reversal is
`010 1^(m-4) 01`, which is also its one-bit right shift, proving the
identity including the empty repeated block at `m=4`.
The previously proved padding/reset identity multiplies
this recovered `t` by `2^p` and adds `2p` width for `p` layers of the
waiting padding. Exploring these explicit reinjection inputs did not
produce a proved infinite sequence of completed returns. Formula (4)
is exact; an observed finite family pattern is not an all-width theorem.

**Gap growth near zero boundaries.** Larger retained boundaries suggested
that some endpoint pairs require progressively larger gaps. No all-width
lower-gap formula was proved. Such finite profiles do not imply that
every actual return sequence must have unbounded gaps.

The useful outcome is the arbitrary-gap carry restriction. A next
symbolic analysis can work with its two prefix templates and forced
zero final recovery carry, while still enforcing actual middle
consistency across time. Repeating larger boundary searches alone has
not supplied that consistency.

## 7. Reproduction and artifact boundaries

```bash
python3 scripts/certify_binary_return_carry_language.py
python3 scripts/validate_binary_return_carry_language.py
python3 -m unittest tests.test_binary_return_carry_language
```

The producer writes
[`binary_return_carry_language_certificate.json`](../results/binary_return_carry_language_certificate.json).
The validator writes
[`binary_return_carry_language_validation.json`](../results/binary_return_carry_language_validation.json).
It imports no `lychrelf` arithmetic or producer graph routines. Tests
include altered carry masks, deleted waiting branches, and false claims
of an infinite actual orbit. All previously frozen packages and the
extension checkpoint are preserved. This package makes no decimal
Lychrel claim and no new actual infinite completed-return claim.
