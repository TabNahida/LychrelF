# Exact eleven-predecessor completions beyond decision depth two

**English** · [简体中文](raw-plateau-completion.zh-CN.md) · [Topic index](topics.md)

## 1. Result and scope

Membership in the exact raw image language $\mathcal P_{11}$, even with
stable compressed endpoints $(1630,1)$ in base 1634, does **not** force
first noncritical inner decision depth at most two. Two explicit accepted
words of width 19 have decision depth three. They have the same first
four folded digit pairs and opposite carry drives. Their next compressed
least significant digits are respectively 1630 and 1629.

These are finite arithmetic counterexamples, each accompanied by all
11 raw predecessor maps. They do not assert that either word is reachable
from the `021` seed. Thus the saved seed orbit's observed depth-two bound
requires information beyond membership in $\mathcal P_{11}$ with the
stable endpoints. The existing uniform bound eight remains valid; the
examples establish only that a uniform bound for this image class cannot
be smaller than three.

No new `021` trajectory maps were computed. The existing base-1634 cap
remains 8190 maps. Earlier source files, proofs, and certificates remain
unchanged. The new positive claims need no SMT unsatisfiability result,
complete coaccessibility computation, or folded-recognizer enumeration.

## 2. Exact finite-width encoding

Retain fixed-width leading zeros. For a low-one word $W=bV+1$ of width
$n=m+1$, write $`V=(v_0,\ldots,v_{m-1})`$ least significant first. The
continuing raw map derived in
[Raw plateau carry depth](raw-plateau-carry-depth.md) is

```math
H=V+R_m(V)+1<b^m,\qquad
  V'=H+R_m(H),\qquad F_b(W)=bV'+1.\qquad\text{(1)}
```

Here $H$ has fixed width $m$ and $V'$ has fixed width $m+1$, including a
possible leading zero. Introduce digits $`h_i,v'_i\in\{0,\ldots,b-1\}`$
and carry bits $`a_i,c_i\in\{0,1\}`$. Exactly one continuing map is
specified by

```math
a_0=1,\quad a_m=0,\qquad
 h_i+b a_{i+1}=v_i+v_{m-1-i}+a_i,\quad 0\le i<m,\qquad\text{(2)}
```

```math
c_0=0,\qquad
 v'_i+b c_{i+1}=h_i+h_{m-1-i}+c_i,\quad 0\le i<m,\qquad
 v'_m=c_m.\qquad\text{(3)}
```

Equation (2) expresses ordinary addition with initial increment one;
$a_m=0$ is precisely the plateau continuation condition. Equation (3)
retains the final carry as the new leading digit. No padding saturation
or normalization occurs. Conversely every solution of (2)--(3) gives the
integer identities (1), so concatenating 11 such layers is equivalent
to the existence of an actual 11-step raw predecessor chain ending in
the specified word.

The search uses unsigned bit vectors of width
$`k=\mathrm{bit\_length}(2b)`$. All digit and carry bounds are
explicit. Each side of (2) or (3) is between zero and $2b-1$, while
$`2b-1<2^k`$. Consequently bit-vector addition and multiplication cannot
wrap, and the equations are ordinary integer equalities. For base 1634,
$k=12$ suffices. Shared center variables enforce both parities directly;
there is no relaxed or sampled center condition.

For the final compressed word put

```math
s_i=v_i+v_{m-1-i}.\qquad\text{(4)}
```

The completion query imposes $v_0=b-4$, $v_{m-1}=1$,
$`s_1=s_2=b-1`$, and either $`s_3>b-1`$ or $`s_3<b-1`$. It additionally fixes
the four outer folded pairs of $W$ to

```math
(1,1),\quad(1630,1630),\quad(3,3),\quad(1630,1631).\qquad\text{(5)}
```

All 11 preceding low-one words are solved simultaneously. The initial
word has width eight and the final word width 19. This replaces the
previous arbitrary-suffix BFS with a bounded exact constraint problem;
it does not construct an unbounded residual automaton.

## 3. Two explicit certificates

All arrays below are least significant first. The canonical drive-one
chain begins with

```text
[1, 431, 152, 672, 718, 1352, 268, 266]
```

and ends after 11 maps at

```text
[1, 1630, 3, 1630, 242, 1624, 1397, 860, 107, 188,
 107, 859, 1398, 1624, 241, 1631, 3, 1630, 1]
```

Its radial sums are

```text
[1631, 1633, 1633, 1873, 1865, 3021, 2258, 966, 295]
```

The drive-zero chain begins with

```text
[1, 804, 16, 1089, 1621, 1573, 256, 72]
```

and ends at

```text
[1, 1630, 3, 1630, 1, 1550, 455, 627, 1131, 483,
 1131, 627, 455, 1550, 1, 1631, 3, 1630, 1]
```

Its radial sums are

```text
[1631, 1633, 1633, 1632, 1551, 2005, 1082, 1758, 1614]
```

The [witness artifact](../results/raw_plateau_completion.json) preserves
every word in both chains, including intermediate leading zeros. The
canonical searches completed in approximately 0.87 and 1.07 seconds with
Z3 4.8.12. Each requested a 15-second solver timeout and an independent
22-second subprocess cap. Solver models may vary with solver version or
heuristics; the saved finite chains are the proof certificates.

## 4. A rigorous boundary-update obstruction

Let $a_i$ be the first-addition carries in (2), and let $d$ be the drive
from the first noncritical inner radial sum. If $s_j\le b-2$, then
$`s_j+a_i<b`$ for either incoming bit, forcing the outgoing bit to zero.
If $s_j\ge b$, it forces that bit to one. A critical sum $b-1$ propagates
the incoming bit unchanged. Therefore the innermost decisive sum among
the first three layers sets

```math
a_{m-1}=d=\mathbf1[s_3>b-1].\qquad\text{(6)}
```

Because $s_0=b-3$, the endpoint digits of $H$ are

```math
h_0=s_0+1=b-2,\qquad h_{m-1}=s_0+d=b-3+d.\qquad\text{(7)}
```

The compressed output's low digit is consequently

```math
v'_0=(h_0+h_{m-1})\bmod b=b-5+d.\qquad\text{(8)}
```

Thus the two certified words give $v'_0=1630$ and $1629$, respectively.
The scalar validator also computes the complete two output words and
checks (8) directly.

Formally, define $B_4(W)$ as the ordered first four folded pairs
$`(w_i,w_{|W|-1-i})`$, $`0\le i<4`$. On the class

```math
\{W\in\mathcal P_{11}: |W|=19,\ (v_0,v_{17})=(1630,1)\},\qquad\text{(9)}
```

there is no function of $`(|W|,B_4(W))`$ that determines the next compressed
least significant digit. The two words have identical inputs to such a
function and different required outputs. This remains an obstruction
when the descriptor additionally records the known predicate
$W\in\mathcal P_{11}$, the stable endpoints, or the shared radial values
$`s_0,s_1,s_2`$.

There is also a direct failure of forward invariance. The drive-zero
word belongs to $\mathcal P_{11}$ and has compressed endpoints $(1630,1)$;
its continuing next word belongs to $\mathcal P_{12}$ and has endpoints
$(1629,1)$. Hence the stable-endpoint subset of $\mathcal P_{11}$ is not
closed under the raw map. The 11-step image condition and stable endpoints
alone cannot serve as a preserved induction hypothesis.

This does not exclude a larger window, a stronger exact history class,
a state carrying additional inner information, or a seed-specific
invariant. It also does not claim that the two words have identical full
predecessor histories; their 11 predecessor chains are different.

## 5. Independent validation and reproduction

The [independent validator](../scripts/validate_raw_plateau_completion.py)
uses only integer arithmetic. For every edge of each saved chain it
computes

```math
Z=W+bR_n(W)+b-1-b^n,\qquad
 F_b(W)=Z+R_{n+1}(Z)+1,\qquad\text{(10)}
```

checks both width bounds, and compares every output digit. It separately
reconstructs the carry scan in (2), all radial sums, the matching four
outer pairs, and both complete next outputs. It verifies 22 predecessor
maps plus two additional maps of these finite witnesses. It does not
import Z3 or any folded image recognizer.

```sh
python3 scripts/validate_raw_plateau_completion.py
python3 -m unittest discover -s tests -p 'test_raw_plateau_completion.py'
```

Optional rediscovery requires the system `libz3` shared library, but no
Python Z3 package:

```sh
python3 scripts/probe_raw_plateau_completion.py
python3 scripts/validate_raw_plateau_completion.py
```

The [constraint builder](../lychrelf/raw_plateau_completion.py) emits the
complete [drive-one formula](../results/raw_plateau_completion_drive1.smt2)
and [drive-zero formula](../results/raw_plateau_completion_drive0.smt2).
The [validation report](../results/raw_plateau_completion_validation.json)
binds its proof sources and input artifacts by SHA-256. Search source
and formula hashes are separately recorded in the witness artifact.

## 6. Intermediate searches and limitations

The [exploration record](../results/raw_plateau_completion_exploration.json)
preserves the initial discovery models and the unsuccessful attempts.

The first encoding used bounded integer variables for the full raw $F$
formula. Input width one returned `unsat`; the input-width-two query did
not return promptly despite its requested two-second solver timeout and
was interrupted. A repeated isolated query hit an eight-second process
cap. Neither unfinished result implies absence. The final discovery
script therefore uses the compressed bit-vector equations and a separate
process wall-clock limit.

A QF_BV width sweep requested three seconds per solver query and six
seconds per subprocess. Input widths two and three returned `unsat`;
widths four through seven returned `unknown`; width eight returned `sat`
in approximately 2.70 seconds, ending the sweep. The first discovered
chain already had depth three and drive one. A matched drive-zero query
then completed in approximately 1.09 seconds. These original models are
preserved even though the canonical drive-one rediscovery selected a
different interior.

An unconstrained drive-one rediscovery selected a different outer
boundary. Its width-19 opposite-drive query returned `unsat` in about
0.75 seconds. This does not classify that boundary at larger widths.
The canonical pair search instead pins the already witnessed common
boundary (5). No general existence claim is made for arbitrary fixed
outer pairs.

An attempted full folded-recognizer check on the first explicit chain
was not available within the initial ten-second tool wait. It supplied
no acceptance or rejection conclusion. Checking the actual finite
integer chain is sufficient to prove image membership, so the preserved
proof does not depend on this potentially expensive control.

No solver `unsat` response is promoted to an independently certified
all-width theorem. The positive conclusions depend solely on the saved
finite arithmetic witnesses. Full coaccessibility, the best uniform
$\mathcal P_{11}$ decision-depth bound between three and eight, and a
proof of the observed seed-specific depth-two behavior remain open.
