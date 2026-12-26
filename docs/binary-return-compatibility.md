# Exact finite-middle compatibility for binary exterior returns

**English** · [简体中文](binary-return-compatibility.zh-CN.md) · [Topic index](topics.md)

## 1. What changes after enforcing an actual middle

The [all-width return construction](binary-buffer-return.md) shows that
the independent-carry exterior graph for $DADADD A^c$ never becomes
empty. Its missing condition is that the carries must come from one
evolving finite middle. This note gives an exact realization criterion
for a prescribed finite local walk and several actual-integer controls.

The outcomes are:

1. A deterministic middle recurrence is necessary and sufficient for
   realizing a specified finite exterior walk by an actual integer.
   It retains the middle's changing width, both boundary carries, and
   the bit discarded from the high block after an overflow.
2. The reset used in the all-width construction is not intrinsically
   incompatible with an actual middle. A four-digit middle `1111`
   realizes its reset and recovery for every exterior width $w\ge3$,
   without a palindrome in those four additions.
3. The actual integer $201487878$ realizes the complete width-seven
   constructed walk $DADADD A^6$ in 24 additions, without a palindrome.
   Its next application of that same prescribed carry walk fails.
4. A longer finite trajectory supplies actual normalized returns with
   unchanged and decreasing zero-buffer depth. Thus even per-return
   nondecreasing depth is false without additional hypotheses.

Here $A=01$ and $D=11$ record two successive numeral-length overflows.
An exterior return means that the two retained endpoint blocks return;
the full integer is strictly larger. No integer cycle, infinite
compatible recurrence, or Lychrel number is proved.

## 2. Exact middle recurrence

Fix an exterior width $w\ge1$, and let the current middle have width
$m\ge0$. Put $B=2^w$, $C=2^m$. Write the actual integer as

```math
n=YBC+MB+X,\quad
0\le X<B,\quad B/2\le Y<B,\quad0\le M<C.\qquad\text{(1)}
```

The total numeral length is $2w+m$. The middle may have leading zeroes;
$R_m$ always reverses exactly $m$ bits. When $m=0$, $C=1$, $M=0$, and
$R_0(0)=0$.

The low-block addition and its outgoing carry are

```math
X+R_w(Y)=X'+\alpha B,\qquad\alpha\in\{0,1\}.\qquad\text{(2)}
```

The actual middle then determines the high incoming carry:

```math
T=M+R_m(M)+\alpha,
\qquad h=\lfloor T/C\rfloor,\qquad U=T-hC.\qquad\text{(3)}
```

Since $T\le2C-1$, $h$ is zero or one. The high sum and overflow are

```math
H=Y+R_w(X)+h,\qquad\delta=[H\ge B],\qquad
Y'=\lfloor H/2^\delta\rfloor.\qquad\text{(4)}
```

Define $e=0$ when $\delta=0$, and $e=H\bmod2$ when $\delta=1$.
The exact new middle is

```math
\boxed{m'=m+\delta,\qquad M'=eC+U.}\qquad\text{(5)}
```

The bit $e$ must not be lost: on an overflow, the high sum has $w+1$
bits and only its first $w$ remain in the high block. Its last bit
becomes the new leading middle bit. It is possible that $e=0$, but the
middle width still grows. Reversing $M'$ at its minimal integer bit
length would then give the wrong next step.

To prove (2)--(5), reverse (1) at its full length:

```math
R(n)=R_w(X)BC+R_m(M)B+R_w(Y).
```

Adding and grouping the low, middle, and high columns gives (2), then
(3), then (4). On an overflow write $H=2Y'+e$; otherwise $H=Y'$.
The resulting integer is

```math
n+R(n)=Y'\,2^{w+m'}+M'\,2^w+X',
```

with exactly the middle and length in (5). All bounds follow directly:
$`0\le U<C`$, $`0\le M'<2^{m'}`$, and the high block remains leading.
This proves the formulas for every width and every finite middle.

**Finite realization criterion.** Suppose a valid width-$`w`$ local walk
prescribes each source and target block, overflow $\delta_t$, and
incoming high carry $h_t$. Choose an initial finite middle $`(M_0,m_0)`$.
It realizes that entire walk if and only if the deterministic recurrence
(2)--(5) produces the prescribed high carry at every step. Once the
carry agrees, the local relation fixes the same target blocks and
overflow. Induction proves sufficiency; the column decomposition proves
necessity.

The criterion is exact, but it is not an automatic decision procedure
over every possible initial middle length. Its scope distinguishes
checking a chosen middle, searching a bounded range of middles, and
proving a statement for all finite lengths.

For an empty middle, (3) gives $h=\alpha$ exactly. Thus even a single
local step can be unrealizable with an empty middle if its freely
chosen high carry disagrees with its low outgoing carry. For nonempty
middles, the carries are linked by the evolving value in (3), not by
a generally valid equality $h=\alpha$.

## 3. Palindromes are a separate compatibility condition

For disjoint endpoint blocks in (1), the integer is a palindrome
precisely when

```math
X=R_w(Y)\quad\text{and}\quad M=R_m(M).\qquad\text{(6)}
```

This allows exact palindrome checks alongside the middle recurrence.
Realizing a local walk does not alone avoid palindromes. Conversely,
absence of palindromes over a finite realized walk is not an infinite
nonpalindromicity proof.

The earlier empty-middle zero-buffer examples remain a control: they
produce a palindrome after one addition. The examples below show that
nonempty middle compatibility cannot simply be dismissed on that basis.

## 4. The reset is realizable, including without a palindrome

For $w\ge3$, set

```math
K_w=(0,3B/4-1),\quad J_w=(0,3B/4),\quad S_w=(6,3B/4).
```

The prior local construction uses $`K_w\xrightarrow{A}J_w \xrightarrow{A}S_w`$, with raw high carries $(1,1,0,0)$.
Take the actual initial middle $M=15$, $m=4$, namely `1111`.
Equations (2)--(5) give the following complete trace, uniformly in $w$:

| Step | Endpoint blocks | Middle width | Middle value | Low carry | High carry | Overflow |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| Start | $(0,3B/4-1)$ | 4 | 15 | — | — | — |
| 1 | $(B-3,3B/4)$ | 4 | 14 | 0 | 1 | 0 |
| 2 | $(0,3B/4)$ | 5 | 6 | 1 | 1 | 1 |
| 3 | $(3,3B/4)$ | 5 | 18 | 0 | 0 | 0 |
| 4 | $(6,3B/4)$ | 6 | 27 | 0 | 0 | 1 |

The middle sums behind this table are, in order,

```math
15+15=30,\quad14+7+1=22,\quad6+12=18,\quad18+9=27.
```

The first two are reduced modulo 16, while the last two use width five
and modulus 32. The inserted high bit is zero at both overflows, so
leading middle zeroes must be retained. The realized integers begin at

```math
n_w=(3B/4-1)B\,16+15B
```

and end at

```math
n'_w=(3B/4)B\,64+27B+6.\qquad\text{(7)}
```

At the start and after steps 1, 2, and 4, the two endpoint words already
fail the equality in (6). At step 3, the endpoints match, but the middle
is `10010`, whose reversal is `01001`; it is not a palindrome. Thus
this entire reset and recovery is nonpalindromic for every $w\ge3$.
This is a family of four-step finite realizations, not a family of
infinite Lychrel trajectories.

For comparison, start instead with middle `11`, of width two. Its
successive middle values are $2,0,0,0$ at widths $2,3,3,4$. It realizes
the same carry sequence but reaches a palindrome at step 3. The
validator preserves both cases, so it cannot silently identify
compatibility with nonpalindromicity.

## 5. An actual realization of the complete width-seven return

The width-seven closed walk in the prior construction has word
$DADADD A^6$, length 24 raw additions, and starts at $S_7=(6,96)$.
It includes the entire projected-shadow prefix, not merely the last
reset and recovery.

With middle width 14 and middle value 1260, the actual integer is

```math
n=96\cdot2^{21}+1260\cdot2^7+6=201487878.
```

Its binary decomposition is

```text
1100000 | 00010011101100 | 0000110
```

The exact criterion verifies every prescribed carry in the full walk.
After 24 additions, it reaches

```math
n'=13194577772550,
```

whose exterior blocks are again $(6,96)$. Its middle now has width 30
and value 3423744. The integer grew from 28 to 44 bits, consistent with
the walk's 16 overflows. No palindrome appears in these 24 additions.

A bounded exhaustive check finds no middle realizing this **specific
prescribed carry walk** at lengths 0 through 13. At length 14, testing
values in ascending order finds 1260 first. The check stops there;
it does not count every length-14 solution or establish a minimum over
other exterior walks, gap lengths, or endpoint widths. It checks 17,644
initial middles in total. Separate early probes also found middles
1484 and 2140 at length 14, which reach the same final integer; the
certificate focuses on the first witness.

Repeating a finite local walk requires evolving the middle, not resetting
it to its initial value. Applying the same prescribed walk to the actual
output middle $(3423744,30)$ fails at raw step index 21, counting the
first step as index zero. Up to that point the prescribed local steps
agree. At that reset step, the expected high incoming carry is one but
the actual middle supplies zero. The middle at the failing source has
width 44 and value 6445672147394.

Thus the full local cycle is realizable once, but this witness cannot
repeat its exact carry sequence immediately. Neither statement answers
whether another middle can repeat it arbitrarily many times, or whether
varying gaps can recur forever.

## 6. Actual normalized returns need not deepen their zero buffers

For an actual integer $n$ of length $L$ with the required endpoint
prefixes, define its disjoint zero-buffer depth as

```math
d(n)=\min\bigl(v_2(n-6),\,h(n),\,\lfloor L/2\rfloor\bigr),\qquad\text{(8)}
```

where $h(n)$ is the first differing high radial bit from the word
$3$: after the leading `11`, count zeroes until the next one, and add
two. Equivalently, $d(n)$ is the largest disjoint endpoint width at
which the low block is 6 and the high block is $3\cdot2^{d(n)-2}$.
The disjointness bound matters for integers with a very long all-zero
middle.

Continue the actual integer from Section 5, without prescribing later
middle carries. It completes 18 successive normalized segments. Their
double gaps are

```text
6,16,19,19,16,19,26,26,10,14,11,14,16,87,59,21,15,6.
```

Two of those segments disprove simple per-return deepening claims.
Pair indices count from the initial pair as zero:

| First-cluster pair | Integer length | Low depth | High depth | Common depth |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 44 | 16 | 15 | 15 |
| 34 | 70 | 16 | 15 | 15 |
| 84 | 128 | 17 | 17 | 17 |
| 106 | 154 | 16 | 15 | 15 |

The segment from pair 12 to pair 34 has gap 16 and preserves depth 15.
The segment from pair 84 to pair 106 also has gap 16, but decreases the
depth from 17 to 15. The latter's exact endpoints are

```math
255213113824729109536346965459506954246
```

and

```math
17127538382408550615315932575945860840851177478.
```

These are actual arithmetic trajectories with compatible carries, not
just finite-graph cycles. No palindrome occurs in either segment or in
the preceding trajectory. They refute unconditional strict increase and
unconditional nondecrease at each normalized return. They do not refute
an eventual statement restricted to a hypothetical infinite normalized
tail, or a condition involving more information than buffer depth.

The trajectory also prevents another tempting extrapolation. At pair
508 a new prefix begins `D A D D`, whereas the normalized pattern would
require `D A D A`. The first deviation is pair 511, corresponding to raw
addition 1023. Thus the initial 18 normalized returns do not continue
in that same language forever. The saved bounded run continues through
4,096 additions, reaches 2,374 bits, and encounters no palindrome in
that finite window. This last observation is only a bounded control.

## 7. Unsuccessful searches and exact limits

An early attempt to rule out the reset from a short carry history failed.
The reset can follow one preceding ordinary pair for suitable middles;
even the last two prescribed shadow pairs admit compatible longer
middles. Most small middles failed at the second reset carry, but that
pattern did not justify an all-length obstruction. The explicit complete
width-seven witness subsequently refuted such an obstruction for the
whole finite walk at that width.

The corresponding saved positive controls use exterior width eight.
Start at the source of the last shadow pair with middle width five and
value 11; the following four raw steps realize that pair and the reset.
Starting at the source of the last two shadow pairs with middle width
11 and value 317 realizes both pairs and the reset in six raw steps.
These were found during an exhaustive exploratory sweep of initial
middle lengths 0 through 14. The validator replays the two actual
integer witnesses; it does not treat the absence of shorter exploratory
witnesses as a separate theorem.

Additional bounded discovery tested the prescribed complete walks at
widths 8 through 12 and middle lengths 13 through 20. It found no
realization in those finite ranges. Widths 8, 9, and 10 were also tested
at middle lengths 0 through 12. All middle values were enumerated in
each listed range, with a 40-second total time cap checked periodically;
the cap was not reached. No shorter-length claim is made for widths
11 and 12, and no all-length impossibility is inferred at any width.

Those larger negative searches are historical exploration records, not
inputs to the theorem or its independent validator. The implementation
exposes the bounded `middle_search` helper so the ranges can be replayed.
The packaged independent exhaustive check is the width-seven minimum
search described in Section 5. No prior exterior-graph width or candidate
cap was raised.

## 8. Independent checks and remaining structural question

The new validator imports no owner arithmetic. It constructs the full
integer, reverses its complete binary word, and adds it directly. Its
carry values are read from the sum below each boundary, independently
of the middle formulas. It checks:

- All 21,142 one-step cases with exterior widths 1 through 5, every
  low/high block, and every middle of lengths 0 through 4. This includes
  682 empty-middle cases and verifies $h=\alpha$ there.
- Both reset families at widths 3, 7, 8, 19, 40, and 128, including all
  palindrome encounters and retained leading middle zeroes.
- The full 24-step realized return, the second-application failure, and
  the independently replayed minimum-middle search.
- The 4,096-step actual trajectory, its 18 complete initial normalized
  segments, the exact depth counterexamples, and the first departure
  from the proposed infinite pattern.

```bash
python3 scripts/certify_binary_return_compatibility.py
python3 scripts/validate_binary_return_compatibility.py
python3 -m unittest tests.test_binary_return_compatibility
```

Artifacts use the `binary_return_compatibility` prefix. Source hashes
bind the new files and frozen dependencies. All previous proof files
remain unchanged. The exact all-length middle recurrence is proved in
Section 2; exhaustive small cases are implementation controls, not a
replacement for that proof.

The remaining problem is coherent recurrence over unbounded time. Any
new invariant must permit the finite reset realizations and the actual
depth decrease above. It must constrain the evolving middle across many
returns, including its increasing width, rather than excluding an
individual reset or assuming monotonic buffer depth.
