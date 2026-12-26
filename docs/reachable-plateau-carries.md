# Reachable plateau carries: a radial quotient and long false stability

**English** · [简体中文](reachable-plateau-carries.zh-CN.md) · [Topic index](topics.md)

## 1. What is proved and what remains open

The last-digit-one plateau map has an exact quotient by opposite
digit sums. For a compressed word of width $m$, only $\lceil m/2\rceil$
radial sums and the width are needed to determine its entire next
word. This is an all-width arithmetic identity, not a fit to a
trajectory or to the complete second-image language.

The carry driving the outer boundary can be determined by the first
noncritical inner sum. For previous reverse-add outputs, an additional
near-mirror relation reduces one frequently observed boundary phase
to a small threshold test. We derive its exact inner update as well.
The remaining forcing bit comes from still deeper columns; the
reduction does not close to a proven finite autonomous system.

An exact obstruction is now available on the actual base-1634
`021` orbit. Two reachable states have identical histories of 2358
consecutive endpoint pairs but different next endpoint pairs. Even
adding compressed width modulo 16 does not distinguish a pair with
2343 identical history states. This gives finite lower bounds on
that particular type of predictor. It does not exclude every finite
state model, a model retaining the exact width, or all longer histories.

The analysis uses only the previously saved prefixes, including
exactly 8190 maps in base 1634. Its terminal word is unchanged and
the trajectory remains unresolved. No new Lychrel number or infinite
orbit is claimed.

## 2. Definitions and the exact opposite-sum quotient

All subscripts in the derivations below use least-significant-first
digits. Leading zeros are retained. Write $W=bV+1$, where $V$ has
fixed width $m$, in base $b\ge3$. As proved in
[Last-digit-one plateaus](one-digit-plateaus.md),

```math
H=V+R_m(V)+1,
```

and a continuing plateau step is

```math
V'=H+R_m(H),\quad |V'|=m+1,\quad F(W)=bV'+1.\qquad\text{(1)}
```

Continuation is exactly $`H<b^m`$. Both raw-map domain conditions
always hold for $W$, and no padding is absorbed. If $H=b^m+J$,
the valid raw image instead ends in two:

```math
F(W)=b^{m+1}+b(J+R_m(J))+2.\qquad\text{(2)}
```

For $`0\le i<m`$, define the symmetric opposite sums

```math
s_i=v_i+v_{m-1-i}=s_{m-1-i}.\qquad\text{(3)}
```

Only the first $\lceil m/2\rceil$ values need to be stored. Each
lies in $`[0,2b-2]`$; an odd center is even. These conditions also
suffice for realization by at least one digit word: split each pair
sum into two legal digits, and halve the center. Distinct words
with the same sums need not have the same numeric value.

Let $c_0=1$ and evaluate the first addition by

```math
c_{i+1}=\left\lfloor\frac{s_i+c_i}{b}\right\rfloor,\qquad
h_i=s_i+c_i-bc_{i+1}.
\qquad\text{(4)}
```

Continuation is exactly $c_m=0$. On continuation, the pair sums of
the intermediate word $H$ are

```math
k_i=h_i+h_{m-1-i}
=2s_i+c_i+c_{m-1-i}-b(c_{i+1}+c_{m-i}).
\qquad\text{(5)}
```

They are symmetric and legal reverse-add input sums. With $d_0=0$,
the second addition gives

```math
d_{i+1}=\left\lfloor\frac{k_i+d_i}{b}\right\rfloor,\quad
v'_i=k_i+d_i-bd_{i+1}\ (0\le i<m),\quad v'_m=d_m.
\qquad\text{(6)}
```

The new opposite sums, now at width $m+1$, are therefore

```math
s'_0=k_0-bd_1+d_m,\qquad\text{(7)}
```

and, for $`1\le i<m`$,

```math
\boxed{s'_i=k_i+k_{i-1}+d_i+d_{m-i}
                  -b(d_{i+1}+d_{m-i+1}).}
\qquad\text{(8)}
```

Equation (8) follows from $`s'_i=v'_i+v'_{m-i}`$ and
$`k_{m-i}=k_{i-1}`$. Only the first half of these new sums is stored;
the rest follow by symmetry. For $m=1$, there is no interior range
in (8), and (7) suffices. The empty compressed word $m=0$ exits
immediately and is handled separately by (2).

**Quotient theorem.** The fixed width and radial vector determine
the whole next raw word, the continuation status, and the next
radial vector whenever the plateau continues. Consequently the
equivalence relation "same width and same opposite sums" is
preserved after one continuing map. No information about the
antisymmetric differences $`v_i-v_{m-1-i}`$ is needed for future
plateau dynamics.

The reduction approximately halves the digit-state dimension. It
does not bound that dimension: the compressed width still increases
by one at every continuing step. In the implementation, the stored
state is radial, while temporary full carry arrays remain useful
for transparent auditing.

## 3. Which interior digit drives the boundary?

Put $a=v_0$, $e=v_{m-1}$, and $A=a+e=s_0$. Assume $m\ge2$
and $A\le b-2$, so the outermost sum decides continuation and
$`c_1=c_m=0`$. The boundary-driving bit is

```math
c=c_{m-1}.\qquad\text{(9)}
```

To determine it, scan $`s_1,s_2,\ldots`$ from outside inward. The
first value other than $b-1$ decides:

* below $b-1$ gives $c=0$;
* above $b-1$ gives $c=1$;
* an entirely critical interior gives $c=0$.

This is the same kill/propagate/generate rule as in the first
plateau test, now with the initial carry already killed at the
outer column. Symmetry makes the first noncritical inner sum the
last noncritical sum encountered before the highest column. An
empty interior, including $m=2$, propagates the zero carry.

For the previous study's boundary update, the intermediate extreme
sum is $S=2A+1+c$. The next endpoint pair depends on this bit even
though the current continuation decision uses only $A$. Thus
depth-zero continuation does not imply autonomous boundary dynamics.

## 4. A near-mirror relation for reachable words

Every compressed state after the first `021` step is the fixed-width
output of an ordinary reverse-add of a shorter word. Suppose such
an output $V$ has low digit $a\le b-2$ and width at least two.
Then its second-highest digit satisfies

```math
v_{m-2}=a+\epsilon,\qquad \epsilon\in\{0,1\}.\qquad\text{(10)}
```

To prove this, let $K$ be the common sum of the two outer digits
in the preceding input, and let $r_j$ be its outgoing carries,
with $r_0=0$. Then $a=K\bmod b$ and $r_1=\lfloor K/b\rfloor$.
The previous output's top digit is
$e=\lfloor(K+r_{m-2})/b\rfloor$. Since $a\ne b-1$, the
possible increment cannot cross a multiple of $b$, so $e=r_1$.
The second-highest output digit is consequently
$`K+r_{m-2}-be=a+r_{m-2}`$. This proves (10), including its digit
bound. The exclusion $a=b-1$ is essential to this argument.

The relation is a genuine reachability restriction inherited from
the preceding reverse-add. It is not asserted for arbitrary
normalized cores or arbitrary words in $L_2$.

## 5. Long constant boundaries and their exact exit mechanism

Consider bases $b\ge6$ and a compressed previous-output word of
width at least three with endpoint pair

```math
(a,e)=(b-4,1),\qquad A=b-3.\qquad\text{(11)}
```

Its current plateau step certainly continues. By (10), define

```math
\epsilon=v_{m-2}-(b-4)\in\{0,1\},\qquad
U=v_1+\epsilon.
\qquad\text{(12)}
```

The first inner sum is $s_1=b-4+U$. Therefore the entering carry
and next endpoints obey the exact law

```math
\begin{array}{c|c|c}
U & c & (a',e')\\\hline
U\ge4 & 1 & (b-4,1)\\
U\le2 & 0 & (b-5,1)\\
U=3 & \text{decided deeper} & \text{according to }c.
\end{array}\qquad\text{(13)}
```

For the endpoint calculation, $S=2b-5+c$ lies between $b$ and
$2b-2$ for these bases. Its low digit is $b-5+c$ and its final
carry is one. Thus the endpoint pair stays fixed exactly when
$c=1$; a carry change to zero decreases the low digit by one.
This is exit from a constant-boundary phase, not exit from the
last-digit-one plateau.

### 5.1 The next inner update still has a deeper forcing bit

When $U\ge4$, let $g=c_{m-2}$, the first-addition carry entering
the second-highest column. We have $c_1=0$ and $`c_2=c_{m-1}=1`$.
Applying (5) at $i=1$ gives

```math
K=k_1=2(U-4)+g.\qquad\text{(14)}
```

The outer second-addition sum is $2b-4$, hence $`d_1=d_m=1`$.
At the next state, the low inner digit is $(K+1)\bmod b$ and
its near-mirror bit is $d_{m-1}$. If $K\ne b-1$, that bit
equals $\lfloor(K+1)/b\rfloor$, so

```math
\boxed{U'=K+1-(b-1)\left\lfloor\frac{K+1}{b}\right\rfloor.}
\qquad\text{(15)}
```

At the critical value $K=b-1$, the low inner digit becomes zero
and the near-mirror bit is still an interior carry. Thus

```math
K=b-1\quad\Longrightarrow\quad U'\in\{0,1\}.\qquad\text{(16)}
```

Either choice forces the next constant-boundary step to leave by
(13). Equations (14)--(16) give a precise inner update but retain
the deeper bit $g$. Treating $g$ as arbitrary is only a relaxation
of the reachable dynamics.

That relaxation cannot prove that all constant-boundary phases end.
For every $b\ge8$, it already contains the self-loops
$U=6,g=1\mapsto6$ and $U=7,g=0\mapsto7$. Neither loop is claimed
to be realizable forever by the full finite-word process. They
show exactly where a proof based only on unconstrained bit forcing
would lose the needed information.

## 6. Evidence on the existing `021` prefixes

The step index $t$ denotes the input state after $t$ completed
maps from `021`, with compressed width $m=t+2$. A record at $t$
contains the carry used to produce state $t+1$. The final recorded
input index in base 1634 is 8189; its resulting state is 8190.

Across its 8190 records, the base-1634 drive is one 6399 times and
zero 1791 times. Its first decisive inner depth is one on 8184
steps and two on five steps. The initial width-two state has an
empty interior and drive zero. The five deeper decisions occur at
$t=430,1443,1752,5750,7473$. This is a finite-prefix observation,
not a uniform radial bound.

The constant pair $(b-4,1)$ appears for substantial intervals:

| Base | Recorded states with this pair | Longest completed interval | Length |
| ---: | ---: | --- | ---: |
| 14 | 17 | 25 through 33 | 9 |
| 26 | 0 | none | 0 |
| 170 | 0 | none | 0 |
| 326 | 585 | 3218 through 3391 | 174 |
| 1010 | 2099 | 1856 through 3698 | 1843 |
| 1106 | 784 | 950 through 1637 | 688 |
| 1634 | 4546 | 2987 through 5345 | 2359 |

In base 1634, the completed intervals have lengths 901, 719, 2359,
and 256, at input indices $543$--$`1443`$, $1794$--$`2512`$,
$2987$--$`5345`$, and $7218$--$`7473`$. The latest interval has 311
recorded states, $7879$--$`8189`$, and is still present at the
saved terminal state $8190$. Thus 312 consecutive states in that
latest phase are known, with 311 outgoing maps audited. Its
permanence is unknown.

The four observed breaks fit (13) exactly:

| Input step | $U$ | $\epsilon$ | Decisive inner depth | Drive |
| ---: | ---: | ---: | ---: | ---: |
| 1443 | 3 | 0 | 2 | 0 |
| 2512 | 2 | 1 | 1 | 0 |
| 5345 | 1 | 0 | 1 | 0 |
| 7473 | 3 | 1 | 2 | 0 |

The two critical cases require the next radial pair and therefore
demonstrate why the equality $U=3$ must not be assigned a fixed
drive in the threshold rule.

## 7. A finite-history lower bound on the actual reachable orbit

For every input index $t$ from 2987 through 5345, the endpoint
pair is exactly $(1630,1)$. At $t=5344$ the drive is one; at
$t=5345$ it is zero. Therefore the endpoint-history sequences

```math
(q_{2987},\ldots,q_{5344})
=(q_{2988},\ldots,q_{5345}),\qquad q_t=(a_t,e_t),
\qquad\text{(17)}
```

are equal and each has length 2358, but their next endpoint pairs
are different:

```math
q_{5345}=(1630,1),\qquad q_{5346}=(1629,1).\qquad\text{(18)}
```

This is a direct counterexample to any deterministic stationary
rule that predicts the next endpoint pair using only the most
recent $h\le2358$ endpoint pairs. It also refutes prediction of
the current entering carry from that history. Both inputs are
states of the same actual `021` orbit; the arbitrary $L_2$ pump
families from the previous investigation are not used.

If width residues are added, the same constant interval supplies:

| Compressed-width modulus | Earlier input step | Later input step | Identical history length |
| ---: | ---: | ---: | ---: |
| 1 | 5344 | 5345 | 2358 |
| 2 | 5343 | 5345 | 2357 |
| 4 | 5341 | 5345 | 2355 |
| 8 | 5337 | 5345 | 2351 |
| 16 | 5329 | 5345 | 2343 |

The two widths in each row are congruent. Each earlier drive is
one, while the later drive is zero. A rule with an exact width or
an additional independent internal state is outside this negative
result. Nor does this finite counterexample establish impossibility
for every history length.

## 8. Exploratory hypotheses and explicit limitations

The first projection tested was the current endpoint pair alone.
In base 1634 it has 1340 distinct contexts and 6850 repeated
occurrences. Comparing each repeat with its first occurrence gives
653 drive conflicts, with the first at steps 8 and 16. Histories
of 2, 4, 8, 16, and 32 endpoint pairs still have respectively
553, 379, 146, 23, and 9 conflicts under that counting convention.
These counts are repeat occurrences, not numbers of distinct
ambiguous context classes. The explicit long-history witness in
Section 7 is stronger than extrapolating those summary counts.

Using two current digits at each end produces 4840 distinct contexts
and 3350 repeats, with no observed conflict. Three digits at each
end produce 7738 contexts and 452 repeats, also without conflict.
This does not prove either projection is closed. Almost every drive
is decided by the first inner sum, and the five critical contexts
do not happen to collide with opposite labels in the observed
prefix. The all-width formula still allows deeper dependence.

The unusually high frequency of drive one is explained in part by
the long constant-boundary phases, including a run of 2359
consecutive drive-one steps immediately before the largest break.
It is not evidence that the drive eventually becomes constant.
The latest phase, with 311 recorded drive inputs, has several
earlier, much longer phases that subsequently ended.

A modulo-$`b-1`$ boundary doubling rule with an unconstrained forcing
bit was another candidate simplification. The exact next-inner
formula shows how the forcing is passed to deeper columns. Its
relaxed self-loops rule out a universal termination argument based
on that relaxation alone. No assertion of randomness, equidistribution,
or a statistical termination probability is made.

The radial quotient is the durable reduction obtained here. A
future invariant would need to constrain reachable radial profiles
or the hierarchy of entering carries while accounting for the
growing width. The observed maximal inner depth of two is only a
candidate property for further proof or refutation, not an invariant
established by these experiments.

## 9. Reproduction and audit

```bash
python3 scripts/probe_reachable_plateau_carries.py
python3 scripts/validate_reachable_plateau_carries.py
python3 -m unittest tests.test_radial_plateau -v
```

The generator reads the existing `results/one_digit_plateaus.json.gz`
and uses each saved row's exact number of completed maps as its
cap. Every generated terminal word must equal that saved terminal
word. It writes summaries to `results/reachable_plateau_carries.json`
and complete per-step boundary/carry records to the corresponding
`.json.gz` file. The independent audit is stored in
`results/reachable_plateau_carry_validation.json` with source hashes.

The audit compares complete small input populations against the
independent complement/two-addition map, checks that equal radial
states have equal full outputs, verifies carry arrays using literal
digit additions, checks the previous-output and stable-boundary
lemmas on complete finite populations, and replays every saved
trajectory with the independent map. The actual history witnesses
are checked from those audited records, including their differing
next endpoint pairs and equal width residues.

The completed audit covers 90,515 small input words in 6569 distinct
radial classes, 39,126 entering-carry checks, 50,845 previous
reverse-add outputs, 45,660 near-mirror endpoint relations, 1650
stable-boundary instances, and 1044 inner-forcing updates. The full
replay checks all 19,683 saved maps, including 8031 reachable stable
phase instances and all five history witnesses. All seven summary
rows and 56 projection reports are recomputed, and three focused
tests pass. Source hashes bind the generator, radial implementation,
validator, independent reference solver, and saved result files.

No search cap was raised, no capped graph was treated as complete,
and no finite observed restriction was promoted to an infinite
continuation theorem. The quotient indices were also reviewed
independently by another research agent.
