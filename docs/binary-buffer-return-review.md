# Independent review of all-width binary exterior returns

**English** · [简体中文](binary-buffer-return-review.zh-CN.md) · [Topic index](topics.md)

## Verdict and precise consequence

No defect was found in the theorem or scope statements in
[the all-width finite-return package](binary-buffer-return.md). For every
`w >= 7`, its independent-carry width-w relation has a closed walk at

```math
S_w=(6,3\cdot2^{w-2})
```

with overflow-pair word `DADADD A^c` for every `c >= 2w-8`. These walks
survive the stated projection/SCC pruning. Thus the current arbitrary-gap
exterior graphs cannot become empty at a later width, even if the existing
resource cap is raised.

This conclusion is specifically about arbitrary-gap local graphs that
allow either incoming high carry independently at each addition. A
fixed-gap or fixed-period filter has different quantifiers and may still
be empty. The earlier individual schedule exclusions do not conflict with
this construction: its chosen gap depends on width and diverges. No claim
of fixed-gap survival, actual integer realization, a compatible recurrent
infinite trajectory, or Lychrel existence is justified or made here.

This review read the owner derivation, module, producer, independent
validator, tests, and validation report. It also uses the already-frozen
[zero-buffer review](binary-zero-buffer-barrier-review.md), whose all-index
shadow recurrence was independently derived. Owner files and the saved
graph remain unchanged.

## Projection from finite radial words

For a finite integer a and `B=2^w`, splitting its bits at radial depth w
gives the exact identity

```math
BF(a)=R_w(a\bmod B)+F(\lfloor a/B\rfloor).
```

The tail fraction is terminating and lies in `[0,1)`. For a shadow source
`(x,z)`, add the two tail fractions and write their sum as `h+theta`, where
`h` is either zero or one and `0 <= theta < 1`. The full scaled high sum
is therefore the local integer sum H plus theta. The threshold B is an
integer, so H and `H+theta` have the same overflow indicator. For either
overflow value delta,

```math
\left\lfloor\frac{H+\theta}{2^\delta}\right\rfloor
=\left\lfloor\frac H{2^\delta}\right\rfloor.
```

For delta one, this follows by writing H as `2k` or `2k+1`; theta remains
strictly below one in both cases. The low sum projects by reduction modulo
B. This proves the projection lemma at every width, without a bound on
how far the finite shadow's nonzero words extend beyond the retained bits.

The chosen tail carry is essential. At width two, shadow source `(6,5)`
has tail fractions `F(1)+F(1)=1`, so its selected carry is one. Its
projected state is `(2,2)`. Carry zero gives high sum three and no overflow;
carry one gives high sum four and an overflow, agreeing with the exact
shadow. Thus the new projection lemma does not say that every arbitrary
carry shadows this source. The earlier zero-buffer coupling lemma has
different, stronger inner-zero hypotheses and deliberately discards
precision after nonoverflows.

## Landing state and symbolic reset

The frozen recurrence reaches `U_8` after six prefix pairs and three A
pairs, and then alternates `U_r -> V_r -> U_(r+1)` with one A per arrow.
To reach `V_(w+1)` uses

```math
3+2((w+1)-8)+1=2w-10
```

A pairs after the six-pair prefix. At the boundary `w=7`, this is four
A pairs, so the indexing is valid from the theorem's first width.

With `B=2^w`, the full state is

```math
V_{w+1}=(B(6B-3),6B-3).
```

Its low residue is zero; its high radial residue is `B-3`. The width-w
word `1^(w-2)01` reverses to `10 1^(w-2)`, of value `3B/4-1`. The landing
state is therefore `K=(0,3B/4-1)`.

The reset identities can be checked directly with no asymptotics. Let
`J=(0,3B/4)`. From K, incoming carry one gives `(B-3,3B/4)` without an
overflow. On the second addition, the low sum is B and the high sum is
`3B/2-1+e`, with `e` either zero or one. Since B is divisible by four,

```math
\left\lfloor(3B/2-1+e)/2\right\rfloor=3B/4-1+e.
```

Thus carry pair `(1,0)` loops at K, while `(1,1)` reaches J, both with
overflow word `01`. From J, carry pair `(0,0)` goes through `(3,3B/4)`
and returns to S, again with word `01`. Inserting k K-loops gives gap
`2w-10+k+2=2w-8+k`. Every threshold and digit inequality holds throughout
`w >= 7`, so these finite algebraic identities prove all larger gaps.

The legality asserted here is local: the relation accepts the chosen
boundary carry. An evolving actual middle is not constructed to supply
the entire prescribed sequence.

## Projection and SCC survival

For a width-w state, project to width `w-1` by retaining the low
`w-1` bits and deleting the innermost high bit. Let a be the deleted
inner low bit and z the deleted inner high bit. The induced incoming
carry is

```math
\widehat h=\lfloor(a+z+h)/2\rfloor\in\{0,1\}.
```

Writing the wider high sum as twice the narrower high sum plus a
remainder in `{0,1}` proves that projection preserves the overflow and
target blocks. Repeated projection therefore maps the whole constructed
closed walk to a closed walk with the same control word at every earlier
width. The chosen gap is at least six, so it satisfies the normalized
minimum gap four. Projection from width seven also covers smaller widths
used by the finite-state seed.

All vertices of a closed walk through a cluster start are in a single
SCC containing that start. None can be discarded as belonging only to an
unfinished A-gap component. By induction over width, its projected
vertices and edges survive the previous retention step, their extensions
are generated, and the projected-edge filter retains their connecting
edges. This proves nonemptiness for the actual complete lift procedure,
not only for an unrestricted local state space. It does not address a
stronger model that retains additional interior compatibility information.

## Escaping recurrence and the finite-depth counterexample

The zero-buffer lower bound applies to the local relation too. Its proof
uses exact local arithmetic with an arbitrary incoming carry at every
step; disjoint actual integer blocks were a sufficient realization, not
an extra property needed for the local calculation. A width-w walk can
be projected to each successively retained precision, where the same
inner-zero guards force the initial A pairs.

For `w >= 16`, a normalized one-segment closed return at S consequently
has gap at least `max(4,floor((w-14)/2))`. If its next D appeared sooner,
repeating that closed segment would put this D inside the forced A
prefix. Together with the explicit construction,

```math
\max(4,\lfloor(w-14)/2\rfloor)
\le c_{\min}(w)\le2w-8.
```

The lower bound tends to infinity, so a fixed finite return gap cannot
work at this coherent zero-buffer start at all widths. For each fixed
finite time window, choosing larger widths moves the reset outside the
window; the projected construction follows the positive shadow there.
Its limiting overflow word is `DADADD A^infinity`, which never finishes
the next gap. Recurrence is lost in the limit. This supplies the missing
quantifier distinction explicitly, rather than treating graph survival
as an existence proof.

The separate width-19 witness starts and ends at `(16134,394224)` with
gap seven. Its high radial value is 32259, and

```math
16134-6=63\cdot2^8,\qquad32259-3=63\cdot2^9.
```

Its zero-buffer depth is therefore exactly eight, not merely censored by
the precision. The review replays all 26 raw additions and verifies the
saved retained vertices and pair edges. Repeating the local cycle
prevents strict depth increase in that finite graph. It does not prove
extension to width 20 or refute increasing depth in actual integer
trajectories. The owner's shortest-return and bounded-discovery counts
are not rerun in this focused review.

## Reproducibility and focused controls

Run:

```bash
python3 scripts/review_binary_buffer_return.py
```

The review script imports no owner arithmetic or validation functions.
It checks 80 selected shadow projections, including words much longer
than the retained widths and the carry-zero negative control above. It
also checks one-bit projections at widths 2, 3, 8, and 17; constructs ten
closed returns at widths 7, 8, 33, 65, and 129 with two or five inserted
K-loops; and checks the exact-depth-eight cycle against the frozen graph.
The return controls contain 1,966 raw additions. These selected cases
support the reviewed algebra and do not replace its all-width proof.

The output `results/binary_buffer_return_review.json` binds this note,
the review script, the owner package, and the prior zero-buffer review
dependencies by SHA-256. It verifies the existing bindings before running.
Neither the owner's full 12,288-projection sweep nor all 90 saved sample
returns is repeated. The result is approval of the stated local-model
obstruction and its limitations, leaving actual interior compatibility
and recurrent infinite realization unresolved.
