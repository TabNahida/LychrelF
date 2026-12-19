# Actual binary reinjection: a modular invariant and an exact center test

## 1. Results and unresolved strengthening

This package continues the [arbitrary-gap carry language](binary-return-carry-language.md).
Its two proved results are:

1. Every completed visible return has a middle divisible by three. More
   precisely, the final four prefix operations already force the waiting
   state to satisfy `M = 2^m (mod 3)`. Every waiting loop preserves this
   condition, and every subsequent reset has middle divisible by six.
2. A finite radial carry path can be completed by an exact, bounded
   central calculation. For either of the two fixed twenty-step carry
   templates, the path plus this center test is **necessary and sufficient**
   for an actual finite middle to realize that template. A radial path
   alone is only necessary.

Two stronger statements remain conjectural: completed returns may always
output at least three zeroes on each side of their middle; and a successful
prefix starting with those zero buffers may always use carry 17 equal to
one. The bounded experiments below support these statements. The attempted
all-width automaton proof reaches its state cap, so neither statement is
promoted to a theorem.

Even proving both statements would reduce the internal-return carry word
to the earlier prescribed template; it would still leave arbitrary finite
waiting gaps and the unresolved question of actual indefinite reinjection.
No actual infinite completed-return orbit is constructed here.

## 2. A residue invariant already forced by the last four prefix steps

Let `R_m` reverse exactly `m` bits, with leading zeroes retained. Since
`2 = -1 (mod 3)`, reversing the powers in the positional expansion gives

\[
R_m(M)\equiv(-1)^{m-1}M\pmod3.                         \tag{1}
\]

Consequently `M+R_m(M)` is zero modulo three at even width, and is
`2M` modulo three at odd width. This holds also for the empty middle:
its value is zero. Write `C=2^m`.

The last four operations of the exact prefix are

```text
L1 F0 L1 P1
```

They respectively send a middle to `M+R_m(M)+1-C`,
`M+R_m(M)` at width `m+1`, `M+R_m(M)+1-C`, and
`C+M+R_m(M)+1` at width `m+1`, subject to their existing domain
conditions. Each operation is evaluated at its current width.

If the starting width is even, the residues and width parities after
these operations are exactly

```text
(0,even), (0,odd), (2,odd), (1,even).
```

If the starting width is odd and its initial residue is `r`, they are

```text
(2r+2,odd), (r+1,even), (0,even), (2,odd),
```

where residues are reduced modulo three. These follow directly from
(1), subtraction/addition of `C`, and the two width increases. Thus the
output at `K=(0,95)` satisfies

\[
\boxed{M\equiv2^m\pmod3.}                              \tag{2}
\]

The invariant requires neither an earlier sixteen-step prefix nor
palindrome avoidance. For a full successful prefix, those preceding
steps simply supply an admissible input to this four-step suffix.

At `K`, set

\[
U=M+R_m(M)-C,\qquad V=U+R_m(U)+1.
\]

Under (2), `U=2 (mod 3)` for **both** width parities. For even `m`,
`V=1 (mod 3)`; for odd `m`, `V=2 (mod 3)`. Hence
`V=C (mod 3)`. A waiting loop gives middle `C+V` at width `m+1`,
which satisfies (2) again. A reset instead gives `r=V-C`, so

\[
r\equiv0\pmod3.                                       \tag{3}
\]

Every actual reset middle is even by the earlier endpoint proof, so it
is divisible by six. Recovery forms `q=r+R_n(r)` and then
`t=q+R_n(q)`, at widths `n` and `n+1`. Equation (1) shows that both
are divisible by three. Therefore every completed return outputs a
middle divisible by three, independently of its finite waiting gap.

This congruence is necessary, not sufficient for reinjection. For example,
the formal reset remainder `r=756` at width 14 is divisible by six and
obeys the inherited reset endpoint bounds. Its two recovery sums are
3780 and 6048; the resulting width-15 middle completes a prefix with
carry 17 equal to zero. This only tests the relaxed remainder conditions:
no actual reset source for this remainder is asserted. Even those
conditions plus recovery therefore do not eliminate the template.
Earlier partial images and finite boundary loops cannot replace full
temporal consistency.

## 3. Open temporal radial rows

Fix one of the necessary prefix carry words

\[
h_0\ldots h_{19}=0^7 1^{10} b 1 0,\qquad b\in\{0,1\}.
\]

For each phase `t`, let `alpha_t` be its low incoming carry,
`delta_t` its width increase, and `e_t` the inserted high middle bit.
For an `F` operation, `e_t=h_t`; for `P`, `e_t=1`; no inserted bit is
used when `delta_t=0`. These are exact middle controls, not the overflow
of a middle's minimal-length representation.

At radial depth `j`, a state stores three twenty-bit vectors:

- `c_t`: the carry entering low column `j`;
- `d_t`: the carry leaving high column `j` toward the already known exterior;
- `k_t`: when `delta_t=1`, the high digit of the next phase already
  prescribed at depth `j` by the preceding radial row.

Initially `(c,d,k)=(alpha,h,e)`. At a new radial row choose the initial
middle's low/high bit pair `(a_0,z_0)`. Process all twenty temporal phases.
For each phase choose the new inward high carry `q_t` and impose

\[
\begin{aligned}
a_{t+1}&=(a_t+z_t+c_t)\bmod2,\\
c'_t&=\lfloor(a_t+z_t+c_t)/2\rfloor,\\
y_t&=a_t+z_t+q_t-2d_t\in\{0,1\},\\
z_{t+1}&=\begin{cases}y_t,&\delta_t=0,\\k_t,&\delta_t=1,\end{cases}\\
d'_t&=q_t,\qquad
k'_t=\begin{cases}0,&\delta_t=0,\\y_t,&\delta_t=1.\end{cases}
\end{aligned}                                                    \tag{4}
\]

The terminal bit pair `(a_20,z_20)` is free. There is **no temporal
cycle condition**: this is a finite prefix, not a periodic orbit. Each
choice satisfying (4) produces a radial successor `(c',d',k')`.
Retaining all choices preserves every actual prefix.

The input word supplies the initial pair at every row. Unrestricted
future input rows allow all four pairs. Requiring three initial pairs
`(0,0)` encodes a middle of the form `000 W 000`.

## 4. Closing the finite center exactly

After peeling `j` pairs from a middle of width `m`, stop at
`j=floor(m/2)`. Its remaining initial center has width `ell` zero or
one, and value `x` zero or a bit. During the twenty phases, this center
grows by the same width increments as the entire middle. It is not
permitted to choose unrelated central carries at successive times.

For the current phase and current center `(x,ell)`, calculate

\[
T=x+R_\ell(x)+c_t.                                      \tag{5}
\]

The center joins the two known outer streams precisely when

\[
\lfloor T/2^\ell\rfloor=d_t.                            \tag{6}
\]

If (6) fails, reject this radial path. Otherwise update

\[
x'=T\bmod2^\ell+\delta_t k_t2^\ell,\qquad
\ell'=\ell+\delta_t.                                   \tag{7}
\]

For an empty center, (6) reduces to `c_t=d_t`; (7) inserts the stored
bit exactly when the width grows. For a one-bit center its reversal is
itself. These cases remove a common ambiguity at the point where the
two radial boundaries meet. After all twenty phases the center has
width at most fifteen, since the prefix adds fourteen bits.

**Exact center criterion.** A specified finite middle realizes the
chosen prefix carry word if and only if some radial path with its
successive input bit pairs passes (5)--(7) for its actual central bit
or empty center.

For necessity, take all digits and carries from the actual integer
additions. Their column equations are (4), and the remaining central
column sums are (5)--(7). For sufficiency, assemble the known outer
digits from a radial path with the successive centers from (7).
Equations (4) satisfy every exterior column, (6) identifies both carry
interfaces, and (5) satisfies every central column. Together they give
the exact full addition at each temporal phase. Induction supplies the
entire finite prefix, with its specified widths and high carries.

Thus this criterion can reject a boundary path that has no finite
middle realization. Its exactness does not establish that the graph of
all radial states can be exhaustively closed within a chosen resource cap.

## 5. Bounded actual-middle evidence

All following ranges retain leading zeroes, and no palindrome filter is
used. The independent validator repeats the experiments on full binary
integers, using ordinary reversal and addition and extracting the
width-seven exterior at every step. Each wait has a 256-loop budget;
a repeated normalized waiting middle is a proved infinite wait by the
earlier exact padding identity. No case in the recorded finite ranges
reaches that waiting budget.

### 5.1 First completed returns and actual reinjection

Every middle of every width zero through sixteen was tested: 131,071
inputs. The outcomes are 2,912 completed returns, 124,237 prefix exits,
and 3,922 proved infinite waits. The completed returns have **62 distinct
output middles with their widths**, all with at least three zero-padding
pairs. Their next attempts yield 23 completed returns, 34 prefix exits,
and 5 proved infinite waits. All 23 next completed returns use `b=1`.
This deduplication avoids reporting merged arithmetic trajectories as
independent evidence for a structural rule.

### 5.2 Three zero buffers and carry 17

Every `000 W 000` middle through total width 24 was tested, including
leading zeroes inside `W`: 524,287 inputs. Every successful prefix in
this range has carry 17 equal to one. The complete per-width success
and failure counts are in the certificate. This is a finite-domain
result; neither a digit-length induction nor an all-width exclusion
has been proved.

### 5.3 The shorter four-step reduction

It is useful to separate the proposed padding mechanism from the
earlier sixteen prefix steps. Start directly at exterior `(32,95)`
and apply `L1 F0 L1 P1`, then the actual waiting/reset/recovery map.
Testing all middles of widths two through fifteen covers 65,532 inputs:
4,184 complete, 58,563 leave this short prefix, and 2,785 enter a proved
infinite wait. Every completed output has at least three zero-padding
pairs. The largest completed gap in this finite range is fourteen.

Dropping the first `L1` destroys this candidate statement. Middle 199
of width eight, starting at the next exterior `(29,98)`, follows
`F0 L1 P1`, reaches waiting middle 811 of width ten, and resets immediately.
Its recovered middle is 540 of width twelve, with only two zero-padding
pairs. This exact control is retained and independently replayed. It
shows why a proof must use more than the final three prefix operations.

The simple relaxed boundary model does not prove the four-step claim:
at inward width three, `L1 F0 L1 P1 WAIT* SUFFIX` still permits all nine
output boundary states of the previous carry-language relation, including
nonzero endpoints. Temporal central-carry consistency is missing there.

## 6. The attempted all-width proof and its exact stopping point

For the carry-zero template, first apply three forced `(0,0)` radial
rows. The resulting frontier sizes are 8,192, 37,376, and 18,720.
Then perform breadth-first closure with all four input pairs allowed,
testing the empty center and both one-bit centers at every expanded
state. The state budget is 100,000.

The saved probe completes 72,866 outgoing rows, containing 82,320
edges, and checks 218,598 center completions. None accepts. Adding the
entire successor row at its final expansion discovers 100,240 states,
leaving 27,374 pending states. The budget is checked after completing
a row; this explains the 240-state overshoot without claiming that
the pending rows were expanded. Its status is
`state_cap_incomplete`.

The ordered complete rows are SHA-256 bound. An independent validator
recreates each row by phasewise set composition and tests centers by
individual bit-column addition, rather than using the producer's
depth-first row enumeration and integer-center arithmetic.

Zero accepting tests in this partial graph are not an emptiness proof:
an accepting state may still be reached through a pending row. There
is no bound on all actual return counts and no all-width carry-zero
exclusion in this artifact.

A separate discovery attempt removed states with neither a successor
nor an accepting center before queueing them. That sound local filter
also reached its 100,000-state frontier; it did not close the proof.
This second probe is not a certificate dependency. No existing fixed-gap
candidate cap was increased, and no partial graph is called complete.

## 7. Reproduction and next mathematical target

```bash
python3 scripts/certify_binary_reinjection_structure.py
python3 scripts/validate_binary_reinjection_structure.py
python3 -m unittest tests.test_binary_reinjection_structure
```

Artifacts are
[`binary_reinjection_structure_certificate.json`](../results/binary_reinjection_structure_certificate.json)
and
[`binary_reinjection_structure_validation.json`](../results/binary_reinjection_structure_validation.json).
The resolution checkpoint and all previously frozen packages remain
unchanged.

The residue invariant is available immediately as an exact necessary
condition. The center criterion provides a reusable way to distinguish
finite-middle realization from an exterior path. The next proof target
is a symbolic invariant explaining the four-step padding phenomenon,
or an effective quotient of the exact temporal automaton that closes
the pending carry-zero decision without discarding center consistency.
