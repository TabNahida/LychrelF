# Universal absorption of padding during binary waiting

## A width-independent three-wait theorem

Let W be the actual partial binary waiting map `L0 P1` at the exterior
`K_w=(0,3*2^(w-2)-1)`, for any exterior width `w>=3`. A middle has an
explicit width and may have leading zeroes. Write `E(M)=1 M 0`, and let
`p(M)` be the maximum number of such outer pairs that can be stripped.
All operations below retain the specified widths.

**Theorem.** If three consecutive waiting loops are defined on a finite
middle M, then W^3(M) belongs to E(all finite middles). Consequently,
for every nonnegative integer g for which all g loops are defined,

```text
p(W^g(M)) >= p(M) + floor(g/3).                         (1)
```

There is no initial-image hypothesis, input-width bound, or assumption
that the middle eventually resets. The three-loop threshold cannot be
replaced by two: `33/width6 -> 83/width7 -> 199/width8` consists of two
successful loops and none of these words has an E pair.

This is a structural bound on every actual waiting trajectory. It does
not classify which middles wait forever or imply that a waiting segment
must end. In particular the known infinite binary families remain
compatible with the theorem.

## Exact map and the finite-center proof

For a middle of value x and width m, put C=2^m and retain width m in
reversal. The first waiting operation is defined when x+R_m(x)>=C and
has value u=x+R_m(x)-C. The second operation is defined when
v=u+R_m(u)+1<C and gives value C+v at width m+1. Thus every successful
loop ends with leading bit one. To prove the theorem it suffices to
exclude a trailing one after three loops.

Use the six temporal phases `L0 P1 L0 P1 L0 P1`. At an inward row,
retain three six-bit vectors: the low incoming carries c, the high
outgoing carries d, and buffered high digits k for growing P phases.
Bit i describes phase i, with phase zero the least significant bit.
The initial state is `(42,21,42)`:

```text
low carries:    0 1 0 1 0 1
high carries:   1 0 1 0 1 0
buffered bits:  0 1 0 1 0 1.
```

For current low/high input bits a,z and inward high carry d', ordinary
column addition gives

```text
c', low_digit = divmod(a+z+c,2)
high_digit = a+z+d'-2d, required to lie in {0,1}.           (2)
```

An L phase outputs these two digits. A P phase outputs low_digit and
the buffered high bit, retaining high_digit as its next buffer. Apply
this rule through all six phases. Every input pair and every inward
high carry is retained; no free carry is identified across distinct
columns or phases.

For input widths at least two, take the first inward row and require
its final low output to be one. This forces input pair `(1,1)` and
gives exactly eight roots. The complete reachable graph is the table
below. Entries list target states, suppressing input labels only in
this display; the certificate retains every input-labelled edge.

| State (c,d,k) | Successors |
| --- | --- |
| (21,0,0) | (20,0,42), (21,0,42) |
| (21,2,2) | (22,1,40), (22,3,42) |
| (21,8,8) | none |
| (21,10,10) | none |
| (21,32,32) | (20,32,10), (21,32,10) |
| (21,34,34) | (22,33,8), (22,35,10) |
| (21,40,40) | none |
| (21,42,42) | none |

There are eight distinct successor edges, or ten edges when distinct
input-pair labels are retained. Each of the eight additional successor
states has no successor. All
sixteen states reject all three possible finite centers: empty, zero,
and one. The exact center condition at each phase is

```text
floor((x+R_n(x)+c)/2^n) = d.                            (3)
```

Retain the low n bits of that sum, append the buffered high bit when
the phase is P, and continue with the resulting width. In particular,
the center grows during the six phases; treating it as permanently
empty or one bit would be incorrect. Equation (3) is checked through
all six operations, giving 48 negative center checks.

Every actual finite word supplies an inward path terminating in one
of these centers. Conversely, the column equations and center glue
the two carry interfaces into ordinary finite-word arithmetic. The
complete graph and rejected centers therefore exclude every finite
input width at least two. The three inputs of widths zero and one
all fail to complete three waits, as direct full-integer arithmetic
also checks. Since a successful third P appends a leading one, every
defined output has both endpoints required for E.

## Iteration, resets, and the scope of the bound

The frozen [waiting identities](binary-waiting-loops.md) prove

```text
W(E(M)) = E(W(M)),
```

with exactly equivalent partial-operation domains. Thus once a pair
is present, it persists through every later successful wait. After
three further waits, remove the already present pairs, apply the
universal theorem to the residual finite middle, and restore them.
Induction over complete groups of three proves (1); the remaining
zero, one, or two waits cannot lose any pair.

For an indefinitely waiting trajectory, (1) forces unbounded E-padding
depth. This does not bound the normalized middle width: g waits add g
bits while the guaranteed removals account for only 2*floor(g/3) bits.
No finite-state or eventual-periodicity conclusion is inferred.

At a reset, each E pair becomes one leading and trailing zero pair.
The frozen recovery calculation preserves that many zero pairs even
when the unpadded final recovery carry is one. Therefore a finite reset
after g successful waits has at least `p(M)+floor(g/3)` zero pairs after
visible recovery. One existing E pair also forces the final prescribed
zero-carry recovery. These implications concern actual arithmetic;
they do not certify that the recovery avoids palindromes.

The independently proved [backward-padding theorem](binary-backward-padding.md)
says that any defined final three waits followed by reset/recovery give
three zero guards. Combining it with (1) yields a stronger bound. If
`S=L0 R1 Z0 F0`, `g>=3`, and `W^g S(M)` is defined, then its output has
at least

```text
p(M) + floor(g/3) + 2 zero guards.                       (4)
```

To prove this, write `g=3q+r`, with `q>=1` and `0<=r<3`. After the first
`3(q-1)` waits, (1) supplies at least `p(M)+q-1` E pairs. Commute them
through the next r waits and strip them. The remaining three waits and
S are still defined by the exact padding-domain identities. The backward
theorem gives three zero pairs on this residual output. Restoring the
stripped pairs adds `p(M)+q-1` zero pairs, proving (4). The two proofs
are independent up to this corollary; no circular language assumption
is used.

For a middle in the last-four image I, the short-gap theorem additionally
supplies three guards for g=0,1,2. Thus every completed visible return
has at least `max(3,floor(g/3)+2)` guards. This is a guaranteed lower
bound, not an assertion that every depth is attained. It makes guard
depth unbounded along completed returns whose waiting counts tend to
infinity; it does not prove that such waiting counts or infinitely many
completed returns exist.

## Discovery, failed representation, and independent verification

Enumerating normalized inputs through width 16 suggested that no three
successive outputs could remain unpadded. The exact sixteen-state graph
replaces that bounded observation as the proof. The two-wait example
above prevents overstrengthening the threshold.

A tempting stronger invariant, `W^3(all) subset E(W(all))`, is false.
The exact path `65/7 -> 163/8 -> 383/9 -> 1018/10` ends at `E(253/8)`.
The stripped word 253 at width eight has no one-wait predecessor. Since
one wait increases width by exactly one, all possible predecessors have
width seven; independently replaying all 128 such inputs proves the
negative membership exactly, with no guessed preimage-width cutoff.
Consequently the three-wait absorption lemma cannot be iterated by
assuming every stripped output remains a one-wait image. Formula (1)
uses universal inputs instead. A separate exploratory scan of normalized
inputs of widths one through fifteen, for at most thirty successful
loops each, found minimum padding `floor((g-1)/2)` at each g from one
through thirty. That stronger half-rate pattern is only a bounded
observation and is not asserted as a theorem.

A direct forward-language attempt still grows rapidly even from all
finite inputs, without the earlier last-four image restriction. The
reduced DFAs after successive L0/P1 operations have sizes
`5,47,105,425,6887`. The final P1 of the third wait has 17643 product
states and reaches the unchanged 100000-subset cap. That incomplete
image is unnecessary: constraining only the bad endpoint yields the
complete small graph. The failed experiment can be replayed with:

```python
from lychrelf.binary_output_language import transform
dfa = ([(0,0,0,0,1,1,1),(-1,)*7], {1}, 0)
for _ in range(3):
    for op, carry in (("L",0),("P",1)):
        dfa, counts = transform(dfa, op, carry)
        print(counts)
```

The independent validator imports no producer arithmetic. It enumerates
all 64 high-carry vectors for each input pair before evaluating the six
columns, recomputes every labelled transition and every growing center,
and checks the sharpness witness using ordinary full-integer reversal
and addition at exterior width seven. It also replays all 8191 initial
middles of widths zero through twelve for up to twelve successful waits.
The same full-integer arithmetic checks every finite reset with at least
three waits in that range against (4). These finite controls test the
implementation; the complete graph, independent backward theorem, and
padding-domain induction establish the all-width, all-g statements.

```sh
python3 scripts/certify_binary_waiting_absorption.py
python3 scripts/validate_binary_waiting_absorption.py
python3 -m unittest tests.test_binary_waiting_absorption
```

The certificate and validation are
`results/binary_waiting_absorption_certificate.json` and
`results/binary_waiting_absorption_validation.json`. Their source maps
bind the reviewed code, proof, tests, and frozen waiting prerequisites.
All 901 non-overview bindings from the language checkpoint are preserved.
