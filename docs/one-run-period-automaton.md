# Deciding a fixed one-run period at every boundary width

The one-run coefficient map permits arbitrary finite boundaries. A fixed
boundary-width search therefore cannot decide whether a given period is
possible. This note instead constructs a finite carry graph for each
**fixed period, nonextreme bulk sequence, and overflow pattern**. Its paths
encode all finite boundary widths. Graph exhaustion proves a scoped
obstruction, while an accepting path constructs a whole nonpalindromic
family and is independently checked by the rational coefficient engine.

The completed graphs exclude periods 4 and 8 in base six, and periods 2,
4, and 6 in bases seven, ten, and thirteen, for a single growing
constant-digit run. In base four, periods 2 and 4 are excluded, and the
known six-step family is recovered automatically. These are statements
about this exact recurrence mechanism, not about all Lychrel trajectories.
No new Lychrel number or mathematical novelty is claimed.

A later [digit-sum growth obstruction](one-run-reverse-automaton.md)
closes period twelve in base six as well. Its combined modular and full
graph certificates strengthen the base-six lower bound to sixteen.
The subsequent [endpoint growth bounds](exterior-growth-bounds.md)
exclude period sixteen as well, making twenty the first unresolved period.

The implementation is [`one_run_periods.py`](../lychrelf/one_run_periods.py).
Complete graphs are saved in
[`one_run_period_graphs.json`](../results/one_run_period_graphs.json).
The [one-run coefficient derivation](one-run-boundary-dynamics.md) supplies
the bulk-period restriction and the separate exact family verifier.

## 1. Fixing the period and the length changes

Let phases be indexed cyclically by $i=0,\ldots,p-1$. Their growing
interior digits satisfy

$$
1\le d_i\le b-2,\qquad
d_{i+1}=2d_i-(b-1)e_i,\qquad
e_i=\left\lfloor\frac{2d_i}{b-1}\right\rfloor\in\{0,1\}.    \tag{1}
$$

The sequence is cyclic, so it avoids the exceptional residue whose next
digit is zero. Consequently $2d_i\ne b-1$, and $e_i$ is the unique stable
carry in a sufficiently long interior. Adding $d_i+d_i+e_i$ gives output
digit $d_{i+1}$ and outgoing carry $e_i$.

Write $\delta_i\in\{0,1\}$ for the length increase at phase $i$, and set

$$
s_0=0,\qquad s_i=\sum_{r<i}\delta_r,\qquad
g=\sum_{i=0}^{p-1}\delta_i.                               \tag{2}
$$

A growing return must have $g\ge1$. If every $\delta_i$ were zero, the
return would preserve the parameter and hence the number itself, whereas
every reverse-and-add step strictly increases a positive integer.
Thus all $2^p-1$ nonzero overflow patterns are considered. Cyclically rotate
the phase labels so that $\delta_{p-1}=1$; the recorded rotation also
rotates the prescribed bulk digits. This changes no mathematical family.

## 2. The two carry fronts and the delayed high digit

At depth $j$ from the two ends of a phase word, let

* $x_i(j)$ be its low digit, counted from the least significant end;
* $y_i(j)$ be its high digit, counted from the most significant end;
* $c_i(j)$ be the carry entering that low column from the exterior;
* $h_i(j)$ be the carry leaving that high column toward the exterior.

If the input length is $L_i$, and ordinary carries are numbered from the
low end, these are $c_i(j)=c_j$ and $h_i(j)=c_{L_i-j}$. Hence the initial
conditions are

$$
c_i(0)=0,\qquad h_i(0)=\delta_i.                           \tag{3}
$$

The low-column equation is

$$
x_{i+1}(j)=x_i(j)+y_i(j)+c_i(j)-b c_i(j+1).                 \tag{4}
$$

For the high column, an overflow inserts a new leading digit and shifts
the output's depth by one. The exact equation is

$$
y_{i+1}(j+\delta_i)
 =x_i(j)+y_i(j)+h_i(j+1)-b h_i(j).                         \tag{5}
$$

When $\delta_i=1$, the missing new leading digit is
$y_{i+1}(0)=1$. When $\delta_i=0$, no such insertion occurs.
All carries are bits because a column sum is at most $2(b-1)+1<2b$.

If the previous phase overflows, equation (5) supplies a high digit for
the **next radial layer**. Store it in a buffer. Thus a state consists of

$$
\left((c_i)_{i=0}^{p-1},(h_i)_{i=0}^{p-1},
       (y_i)_{\delta_{i-1}=1}\right).                     \tag{6}
$$

There are $g$ buffered digits. High digits at phases with
$\delta_{i-1}=0$ are derived within the current layer from (5), rather
than stored. The phase rotation ensures that $y_0$ is always buffered.

The unique exterior state is

$$
I=((0)_i,(\delta_i)_i,(1)_{\delta_{i-1}=1}).                \tag{7}
$$

Only its first outgoing layer requires every $y_i(0)>0$, ensuring
canonical positive input words in every phase. Later layers allow zero
digits. Low digits are always allowed to be zero.

## 3. Exhaustive transition generation

Choose the first low digit $x_0\in\{0,\ldots,b-1\}$. Given current
$x_i,y_i$, equation (4) forces both the next low carry and the next phase's
low digit:

$$
(c_i',x_{i+1})=\operatorname{divmod}(x_i+y_i+c_i,b).         \tag{8}
$$

For each possible next high carry $h_i'\in\{0,1\}$, compute

$$
z_i=x_i+y_i+h_i'-b h_i.                                  \tag{9}
$$

Reject it unless $0\le z_i<b$. If $\delta_i=0$, set $y_{i+1}=z_i$
and continue within the layer. If $\delta_i=1$, store $z_i$ in the
next state's buffer at phase $i+1$ and take the current $y_{i+1}$ from
the old buffer. After phase $p-1$, require the computed $x_p=x_0$.

This generates every transition: every valid column assignment has one
of the enumerated $x_0$, the low carries are forced by division, and its
high carries occur in the enumerated bit choices. Conversely, all returned
digits and carries satisfy (4)–(5) and the digit ranges. The recursive
implementation prunes invalid partial assignments and visits at most
$b2^p$ complete first-digit/high-carry choices per state before pruning.

### A separate affine solve

The module also retains a second implementation for verification. It
enumerates all $2^{2p}$ choices of next low and high carry bits. With those
fixed, every digit is affine in $x_0$ as the phase equations are traversed:
$x_i=a_i x_0+b_i$, $y_i=u_i x_0+v_i$. The cyclic equation becomes

$$
(a_p-1)x_0+b_p=0.                                        \tag{10}
$$

It either forces one integral digit, rejects the assignment, or, when
both coefficients vanish, checks all $b$ possible first digits. The two
algorithms eliminate variables in different orders and agree on all
tested complete edge sets. The independent saved-graph audit additionally
enumerates whole high-carry bit vectors and evaluates ordinary integer
equations directly.

## 4. The bulk target and nonpalindrome marks

The fixed interior state is

$$
B=((e_i)_i,(e_i)_i,(d_i)_{\delta_{i-1}=1}).                \tag{11}
$$

At $B$, the choice $x_i=y_i=d_i$ supplies a self-transition by (1).
This is the exact meeting condition for the two carry fronts. It works
for either parity of the remaining constant-digit interval: every central
column receives and emits $e_i$.

To exclude palindromes in every phase, append a $p$-bit mark to (6).
At a layer, mark phase $i$ whenever $x_i\ne y_i$. Marks accumulate by
bitwise union. The accepting condition is the state $B$ with every phase
marked. Since the mismatched positions remain opposite each other for
every interior length, these are universal nonpalindrome witnesses.

If no finite boundary mismatch exists at a phase, all its paired boundary
digits match and its remaining interior is constant. That whole phase is
palindromic. Thus the mark requirement is necessary as well as sufficient
for the one-run families under consideration; it is not a heuristic test.

The number of carry-buffer states is at most $4^p b^g$. Including marks
gives the explicit finite bound

$$
\#\text{states with marks}\le 8^p b^g.                    \tag{12}
$$

The first-layer canonical restriction is handled by a separate initial
edge set. Revisiting the same carry-buffer values at a later layer does
not reimpose the leading-digit restriction.

## 5. Why an accepting path constructs an infinite family

Suppose an accepting path has $m$ layers. For phase $i$, form the width-$m$
prefix and suffix

$$
Y_i=y_i(0)y_i(1)\cdots y_i(m-1),\qquad
X_i=x_i(m-1)\cdots x_i(1)x_i(0).
$$

Define, for every integer $k\ge1$,

$$
N_{i,k}=\operatorname{value}_b(Y_i\,d_i^{\,k+s_i}\,X_i).
                                                               \tag{13}
$$

Its length is $2m+k+s_i$, and its leading digit is nonzero by the first
layer check. Equations (4)–(5) verify every exterior column. At the path's
end, both incoming carry fronts are $e_i$. Equation (1) verifies all
remaining central columns, however many there are. In an overflowing
phase, the last exterior high-column output lies at depth $m$ of the next
word; the final buffer equality in (11) ensures that this extra position
also has digit $d_{i+1}$. This accounts for the increment in $s_{i+1}$.
The two fronts do not conflict even if only one central input digit remains.

Therefore the actual integer reverse-and-add equations are

$$
T_b(N_{i,k})=N_{i+1,k}\quad(i<p-1),\qquad
T_b(N_{p-1,k})=N_{0,k+g}.                                 \tag{14}
$$

Every phase has a marked mismatch and is nonpalindromic for every $k\ge1$.
Since $g>0$, equation (14) iterates indefinitely on that same fixed domain.

The implementation does not rely solely on this graph interpretation for
positive claims. With $H_i=\operatorname{value}(Y_i)$,
$Z_i=\operatorname{value}(X_i)$, and $\alpha_i=d_i/(b-1)$, it computes

$$
A_i=(H_i+\alpha_i)b^{m+s_i},\qquad
C_i=Z_i-\alpha_i b^m,\qquad N_{i,k}=A_i b^k+C_i.           \tag{15}
$$

It passes every phase through the separate exact reversal formula, checks
all coefficient identities in (14), and invokes the generic one-run
boundary certificate on the initial coefficients. The certified common
domain is $k\ge1$.

## 6. Why every such recurrence gives a path

Conversely, consider a nonpalindromic cycle with period $p$ consisting of
fixed finite ends and one growing constant-digit run in each phase.
The [bulk argument](one-run-boundary-dynamics.md) excludes extreme digits
on a cycle and forces (1). For all sufficiently large parameters the
length increments are fixed bits $\delta_i$, and the total growth is
$g>0$.

Choose a common finite depth $m$ larger than every fixed prefix and suffix.
Pad the shorter boundaries with their adjacent growing digit. Increasing
the initial run parameter if necessary leaves at least one interior digit
in every phase. Absorbing the resulting fixed shift into a new parameter
$k$ puts the words into exactly (13): their lengths differ by $s_i$,
so their central run lengths differ by the same amounts.

Increase $m$ further if needed so that all low and high carry fronts have
entered their stable bulk values $e_i$. This is possible because a
nonextreme cyclic bulk avoids $2d_i=b-1$; a wrong incoming carry is reset
after at most one interior position. The exterior columns then start at
(7), follow precisely (4)–(5), and reach (11). At each nonpalindromic phase,
some finite mirrored pair differs; a sufficiently large common $m$
includes it, so every phase is marked.

Thus an accepting finite path exists if and only if this specified
period/bulk/overflow pattern admits a nonpalindromic one-run growing cycle.
The padding may change the parameter origin in this completeness argument,
but it does not impose any numerical bound on the boundaries or remove a
possible infinite family. It is a proof of existence/nonexistence of this
mechanism; binding a separately supplied scalar seed is a different task.

## 7. Complete negative decisions and the positive control

The default survey enumerates every nonzero overflow pattern in each row.
All graphs in the table exhaust without acceptance. The state count sums
reachable state/mark pairs over the row's separate patterns; it is not a
count of numerals or inequivalent families.

| Base | Initial bulk digit | Period | Overflow patterns | Sum of reachable state/mark pairs |
| --- | ---: | ---: | ---: | ---: |
| 4 | 1 | 2 | 3 | 8 |
| 4 | 1 | 4 | 15 | 16 |
| 6 | 1 | 4 | 15 | 136 |
| 6 | 1 | 8 | 255 | 4,080 |
| 7 | 2 | 2 | 3 | 40 |
| 7 | 2 | 4 | 15 | 180 |
| 7 | 2 | 6 | 63 | 7,522 |
| 10 | 3 | 2 | 3 | 16 |
| 10 | 3 | 4 | 15 | 148 |
| 10 | 1 | 6 | 63 | 115 |
| 10 | 3 | 6 | 63 | 115 |
| 13 | 4 | 2 | 3 | 38 |
| 13 | 4 | 4 | 15 | 198 |
| 13 | 4 | 6 | 63 | 389 |

In base six, the only nonextreme cyclic orbit is $1,2,4,3$, up to phase
rotation, and its primitive period is four. Hence any possible one-run
cycle has period at least twelve from these rows alone, and its period
must be a multiple of four. The subsequent
[period-twelve closure](one-run-reverse-automaton.md) strengthens this to
**at least sixteen**, with growth divisible by five.

In base seven the recurrent digits are $2,4$, and in base thirteen they
are $4,8$. In base ten they are the six-cycle $1,2,4,8,7,5$ and the
two-cycle $3,6$. Enumerating all overflow patterns for one representative
of each bulk orbit covers its rotations as well. Thus in each of bases
7, 10, and 13, any such cycle must have period **at least eight**.
These lower bounds concern the one-run recurrence architecture only.

As a positive control, start base four with bulk digits $2,1,2,1,2,1$
and overflow pattern $(0,1,1,0,0,1)$. The graph search finds a path of
depth thirteen without being given its boundary digits. The extracted
family is a rotated and padded version of the published Seal family,
with period six and growth three. It passes every exact coefficient
transition and direct digit checks. More precisely, its phase i equals
stored reference phase (i+2) modulo six at reference parameter
`k-1+3*floor((i+2)/6)`. All twelve input/reversal coefficient pairs agree
under this substitution; k>=1 lies inside the reference domain k>=0.
This full-cycle identity, including cycle wraps, establishes the stated
equivalence rather than an agreement of a few numerical values.
Together with the base-four negative
rows, this shows that six is the minimum possible period for this
nonpalindromic one-run recurrence mechanism in base four.

## 8. The longer base-six attempt and its initially unresolved cases

The optional period-twelve profile enumerates all 4,095 nonzero overflow
patterns at a limit of 200,000 state/mark pairs per pattern. Exactly 4,093
graphs exhaust. Two patterns reach the state limit:

```text
010101010101
101010101010
```

Both overflow bit strings are alternating and are rotations of each other;
their alignments with the prescribed bulk sequence remain separate cases.
Neither limited run reaches the bulk target within its explored region.
That is not a proof that the full graph cannot reach the target. The
period-twelve question was unresolved after this experiment. The runs explore 458,070
state/mark pairs in total: 400,000 belong to the two limited graphs.

The compact artifact
[`one_run_period_twelve_probe.json`](../results/one_run_period_twelve_probe.json)
records every pattern's status, exact counts, and a SHA-256 digest of the
full generated report. It does not save all intermediate graph nodes for
this larger optional profile. The default smaller-period artifact saves
its complete graphs and has a separate exhaustive edge audit. The
period-twelve profile is retained as an exploratory narrowing of the next
target, not as an all-period obstruction.

A subsequent targeted follow-up raised the limit to 1,000,000 states for
each of the two alternating patterns. Both again reached the state limit;
each contained 999,936 distinct carry-buffer states and no reached bulk
target. The saved
[follow-up summaries](../results/one_run_period_twelve_alternating_followup.json)
preserve these negative paths as unresolved outcomes. More finite states
do not turn them into a nonexistence certificate. The existing script
with `--base-six-period-twelve --max-states 1000000` reproduces these two
rows as part of the complete 4,095-pattern profile.

These two mathematical cases are now excluded by
$\gcd(2^{12}-1,5)\mid gd$: the divisor is five, every nonextreme base-six
digit is coprime to five, and both patterns have $g=6$. The
[complete follow-up](one-run-reverse-automaton.md) regenerates and saves
all 858 graphs surviving this modular filter and independently audits
them. Together with 3,237 modular exclusions, this decides all 4,095
period-twelve patterns. The old capped outcomes above remain historical
experiment records, not the basis for the new exclusion.

## 9. Reproduction and limitations

Run from the repository root:

```bash
python3 scripts/probe_one_run_periods.py
python3 scripts/validate_one_run_periods.py
python3 -m unittest tests.test_one_run_periods -v
```

The longer exploratory profile is separate:

```bash
python3 scripts/probe_one_run_periods.py --base-six-period-twelve
```

The independent default-graph audit passes 14,223 complete edge-set checks
and 14,076 recorded edges, covering all 594 negative graphs and the positive
control. Its integer oracle makes 5,940 distinct exhaustive edge enumerations
after caching repeated carry-buffer states. It also verifies all six
positive-control polynomial identities and 24 actual integer additions.
The record is
[`one_run_period_validation.json`](../results/one_run_period_validation.json).

The tests compare both exact transition solvers on every reachable
base-six period-four state, recover the known base-four family and check
its actual digits at several parameters, enforce canonical leading
digits only at the first layer, reject malformed bulk sequences, and
ensure that state-budget exhaustion is never reported as a negative decision.

No finite boundary-width limit is used in a completed graph decision.
There is a finite list of tested periods and a state-budget condition;
both are explicitly reported. A different period, a different number of
growing runs, a repeated block with multiple distinct digits, or an
unclosed trajectory with increasing finite ends remains outside these
obstructions. The result supplies no decimal Lychrel construction and no
general termination theorem.
