# Independent review of the single-extra binary overflow theorem

**English** · [简体中文](binary-single-extra-overflow-review.zh-CN.md) · [Topic index](topics.md)

The review found no correctness defect in the all-parameter proof for
the schedules `11(01)^k`, for every k>=0, in
[the theorem document](binary-single-extra-overflow.md). The independent
finite controls below reconstruct local relations from scalar bit
arithmetic, without importing the schedule implementation or producer.
The arbitrary-width conclusion rests on the analytic proof, not on these
bounded controls.

## 1. The post-overflow bound

When the incoming low digit is one, both reversed input blocks have
leading digit one. Their first pair sum is two, giving output zero and
carry one. Before the first subsequent output one at position r, each
pair sum is forced to one. Thus the weighted input sum is at least
`3B/2-B/2^r`, while the reversed output is at least `B/2^(r+1)`.
Their half-sum is at least `3B/4`. Here r<m, so the division by two
does not introduce a hidden half-integer loss. If the output is all
zero, the weighted sum is exactly `3B/2-1`, giving the weaker sharp
bound `3B/4-1`. These cases are exhaustive, including m=2.

The review enumerated every input state and both high carries at each
width four through nine. The minimum output value `Y'+R_m(X')` after
a compulsory overflow is exactly `3B/4-1` at every audited width.

## 2. Completeness of the inverse ordinary-pair calculation

The reversed carry identity has the correct terminal term:

```math
L=R_m(b)+3Q+2C.
```

It follows by shifting the finite carry sum, including its last carry;
dropping `2C` would change the inverse proof. For an overflowing
predecessor of a proposed target extension, the high equation forces
`3B/2-5 <= L <= 3B/2-1`.

The three carry eliminations in the theorem are exhaustive. If c2=1,
c3=1 gives a lower bound strictly above that interval. If c2=c3=0,
carry cannot restart at a subsequent output-one position, and a final
restart contributes at most two. The resulting upper bound is below
the interval even at the smallest case B=16: 18<19. In the remaining
case c2=0,c3=1, stopping before the last position loses at least six
from the weighted carry contribution; a final restart cannot repair it.
Thus the surviving pattern has exactly the stated initial bits and
uninterrupted carry tail. At m=4 that tail is the single position c3,
so the empty repeated-bit range causes no exception.

The first, nonoverflowing inverse step then has
`3Q+2C=e-f-h0` in the interval [-2,1]. Its only possible nonnegative
value is zero: a nonzero Q contributes at least three, and a nonzero C
at least two. This forces carry-free addition and `e=f+h0`.

The converse predecessor formulas also hold. Divisibility of X by four
makes the first two reversed bits zero. In the bad cases X<B/2 forces
its last reversed bit to zero. All remaining allowed reversed bits lie
under one-bits of `3B/4-2+f`, so subtracting R_m(X) produces exactly
the required carry-free digit split and an admissible high block Y.
This proves sufficiency as well as the stated necessary value of
`H=Y+R_m(X)`.

Independent exhaustive reconstruction at widths four through nine
confirms all complete predecessor sets' H values. Each of the three
bad extensions has H=`3B/4-2`; the good extension has H=`3B/4-1`.
There are B/8 predecessors for each bad target and B/4 for the good
target. The finite checks retain both free carries on both steps.

## 3. Unbounded schedule length from a finite relation identity

At width three, the sixteen even-low states and exact relations
A=`01`, D=`11` were reconstructed independently. The review checks
the full Boolean relation identity `A^4=A^3`. Multiplying on the
right by A proves `A^k=A^3` for every k>=3; this is not a numerical
pattern extrapolation.

Both `DA^2` and `DA^3` have exactly one cyclic vertex, `(2,5)`.
The independent checker tests reachability from each vertex back to
itself, retaining every cycle length. Therefore every infinite local
pulse path eventually stays at that vertex, even if its states were
not assumed periodic. The exceptional k=0 graph is acyclic at width
three. A separate complete width-seven graph for k=1 has 4096 states
and 8855 edges and is acyclic. These checks also avoid assuming a
digit return period equal to the overflow period.

## 4. Prefix induction and the infinite-word argument

At the pulse immediately after an ordinary pair, the source of that
pair follows a compulsory overflow. The post-overflow lower bound
therefore applies at exactly the source used in the inverse lemma.
Once width m-1 is fixed, its four possible extensions are the four
targets in that lemma, and only the good one survives. This establishes
eventual fixation to S_m separately for each finite m.

For a genuine trajectory, its numeral eventually exceeds 2m digits,
so the high and low blocks are disjoint before using any fixed-width
local relation. The proof does not posit a finite numeral with infinitely
many fixed digits. For one fixed k, choose increasingly late whole
pulse segments and take a diagonal subsequence of their finitely many
phase digits and carry bits. Both segment endpoints have every fixed
prefix S_m. The column equations are finite at each coordinate and
therefore survive this limit.

At the resulting exterior pair (-6,-3), both radial words are eventually
one. Deep pair sums equal two, so the incoming high carries are forced
to one and the high update has no ambiguous infinite critical tail.
The low update adds two negative integers, hence remains eventually
one; the high output also has an eventual one tail. Among such words,
the real digit value selects the eventually-one representation of a
dyadic number uniquely. The proof consistently uses that representation.

The displayed real values independently give the two initial overflowing
steps and the `01` doubling rule. The forced next pulse has low value
`-3*2^(k+3)`, divisible by four, while the required endpoint is -6,
congruent to two modulo four. Thus the limiting segment is impossible.
This contradiction excludes arbitrary infinite actual trajectories with
the stated eventually repeating schedule, as well as stabilized returns.
It does not exclude schedules with several optional overflows.

## 5. Reproduction

The [independent scalar script](../scripts/review_binary_single_extra_overflow.py)
and [saved review](../results/binary_single_extra_overflow_review.json)
retain the finite controls and source hashes. The tests are a separate
audit of the all-width derivation above and in the theorem document.

```bash
python3 scripts/review_binary_single_extra_overflow.py
```
