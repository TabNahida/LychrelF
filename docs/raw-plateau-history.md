# Exact seed selection, a twelve-predecessor counterexample, and the deepest carry frontier

**English** · [简体中文](raw-plateau-history.zh-CN.md) · [Topic index](topics.md)

## 1. Results and limits

Three conclusions refine the preceding
[eleven-predecessor completion result](raw-plateau-completion.md).

1. In every even base $b\ge4$, a width-$`n`$ word with the maximum possible
   $n-2$ consecutive raw plateau predecessors has a unique width-two
   ancestor. Its compressed residue modulo $b-1$ identifies that ancestor.
   One specified residue therefore selects exactly the continuing `021`
   branch inside this maximal-history class.
2. Merely increasing fixed history from eleven to twelve predecessors
   does not prove decision depth at most two. An explicit base-1634
   $\mathcal P_{12}$ word has stable compressed endpoints $(1630,1)$
   and first noncritical inner depth three, with drive one.
3. In the stable-endpoint base-1634 $\mathcal P_{11}$ class, drive-one
   words have decision depth at most **seven**, improving the general
   bound eight for that sign. If depth eight is attained, its drive must
   be zero and its word width at least 22. Attainability at depth eight
   is not established.

The seed selector is conditional on a history depth that grows with the
word width. It is not a bounded-state proof of the seed orbit, nor does
it prove the observed seed-specific depth-two bound. The new finite
witness and complete carry-frontier calculation have independent
arithmetic validators. No result uses a solver `unknown` as rejection
or promotes finite-width `unsat` responses to an all-width theorem.

No `021` maps beyond the saved 8190-map base-1634 prefix were computed.
A separate finite control over all 817 possible width-two ancestors
used a cap of 32 maps per ancestor; its `01` branch reaches only saved
`021` input step 31. These short comparison chains are stated separately
from the unchanged main trajectory cap.

## 2. A width-dependent residue invariant

Words are least significant first and retain leading zeros. For a
continuing low-one word $W=bV+1$, write $`|V|=m`$ and

```math
H=V+R_m(V)+1<b^m,\qquad V'=H+R_m(H).\qquad\text{(1)}
```

Modulo $B=b-1$, fixed-width reversal preserves value. Consequently

```math
V'\equiv4V+2\pmod B.\qquad\text{(2)}
```

After k continuing raw maps from any compressed ancestor d,

```math
V_k\equiv4^k d+q_k\pmod B,\qquad
q_k=2\sum_{j=0}^{k-1}4^j=\frac{2(4^k-1)}3.\qquad\text{(3)}
```

The quotient in (3) is an integer before reduction. No inverse of three
modulo B is assumed. In particular, for the `021` input at step t,
whose compressed width is $t+2$,

```math
V_t\equiv\frac{8\cdot4^t-2}3\pmod{b-1}.\qquad\text{(4)}
```

This is also the modulo-$`b-1`$ consequence of the exact carry-corrected
polynomial recurrence in
[Last-digit-one plateaus](one-digit-plateaus.md): every carry changes the
digit sum by a multiple of $b-1$.

The two previous width-19 $\mathcal P_{11}$ counterexamples have residues
478 and 1475 modulo 1633, while the width-19 `021` residue is 1396.
The new width-20 $\mathcal P_{12}$ witness has residue 1346, while the
required `021` residue is 687. Thus none of these three explicit words
is on the continuing `021` branch at its stated width. This proves a
particular exclusion; it does not show that the residue and fixed
$\mathcal P_{11}$ or $\mathcal P_{12}$ membership together force depth two.

## 3. Maximal history gives an exact seed selector

A width-one low-one ancestor can only be W=1. In every base $b\ge3$,
its raw image is the fixed-width two-digit word `12`, ending in two.
Therefore it supplies no continuing raw predecessor chain. Since every
raw map adds exactly one digit,

```math
\mathcal P_k\cap\{\text{width }n\}=\varnothing
\quad\text{when }k\ge n-1.\qquad\text{(5)}
```

For a width-$`n`$ word in $\mathcal P_{n-2}$, its initial ancestor has
width two and must be $W_0=1+bd$ for a digit d. Its compressed word
has width one, so the first continuation condition is

```math
2d+1<b.\qquad\text{(6)}
```

For even b this means

```math
0\le d\le b/2-1.\qquad\text{(7)}
```

These are exactly the possible continuing width-two ancestors. Let
$k=n-2$. Because B is odd, $4^k$ is invertible modulo B. Equation (3)
therefore recovers d uniquely modulo B:

```math
d\equiv4^{-k}(V-q_k)\pmod B.\qquad\text{(8)}
```

The interval (7) lies inside $`[0,B-1]`$, so it contains at most one
representative. Two different width-two ancestors cannot merge at a
later common width: their residues are already different. There are
at most b/2 words of each width in the maximal-history class, with fewer
when some ancestor chains have ceased to continue.

**Exact seed-selector theorem.** Let b be even, $b\ge4$, and $n\ge3$.
For a width-n word $W=bV+1$ known to belong to $\mathcal P_{n-2}$,

```math
V\equiv q_{n-2}\pmod{b-1}\qquad\text{(9)}
```

holds if and only if its width-two ancestor is `01`. Equivalently, W
is the corresponding continuing `021` state, since $F_b(01)=021$.

Indeed, (8) then gives $d\equiv0\pmod B$, and (7) forces d=0.
The converse follows from (3). Determinism of the actual raw map gives
the unique full finite chain, including every width and leading zero.
If the `01` chain has already exited the plateau before the required
width, no maximal-history word satisfies (9).

This describes exactly what the residue does and does not supply. A
residue can identify an ancestor **after** maximal exact history has
been proved; it cannot establish the missing history for an arbitrary
word. The implementation's candidate-ancestor function is explicitly
named and documented to retain this distinction.

### 3.1 What parity and normalization already impose

Modulo $b+1$, fixed-width reversal obeys
$R_m(X)\equiv(-1)^{m-1}X$. A compressed raw-image word V of odd width
m is a reverse-add output of an even-width word, and hence
$V\equiv0\pmod{b+1}$. If m is even and there are two raw predecessors,
the previous compressed word U has odd width and residue zero. Thus
$U+R(U)+1\equiv1$, and its reverse-add output has residue two. Therefore
all words in $\mathcal P_2$, with compressed width $m\ge3$, obey

```math
V\equiv\begin{cases}0,&m\text{ odd},\\2,&m\text{ even}\end{cases}
\pmod{b+1}.\qquad\text{(10)}
```

This parity residue is already automatic in both $\mathcal P_{11}$ and
$\mathcal P_{12}$; it cannot distinguish the displayed counterexamples
from the seed by itself. The initial compressed `021` word also has
the prescribed even-width residue two. Finally, a raw low-one word
cannot absorb a normalization pair $(b-1,0)$, because its low digit is
one. In this plateau class, normalization supplies no additional choice
of width or hidden padding history.

## 4. An explicit twelve-predecessor depth-three word

The new finite chain starts at width eight with

```text
[1, 206, 1621, 1545, 16, 1334, 1201, 1060]
```

and after twelve continuing raw maps ends at width twenty with

```text
[1, 1630, 3, 1630, 320, 1481, 1261, 267, 1497, 748,
 749, 1497, 267, 1262, 1480, 319, 1631, 3, 1630, 1]
```

Its compressed radial sums are

```text
[1631, 1633, 1633, 1951, 1800, 2741, 1529, 1764, 2245, 1498]
```

Thus the stable outer sum is 1631, the next two sums are critical at
1633, and the third inner sum is 1951, giving drive one. The next
compressed low digit is 1630. All thirteen words of the predecessor
chain are retained in the
[history certificate](../results/raw_plateau_history.json).

The exact QF_BV query fixed the four previously witnessed outer folded
pairs and solved the complete twelve-step digit/carry chain. It used an
eight-second solver timeout and an independent eleven-second process
cap, returning a model in approximately 1.95 seconds. The
[full formula](../results/raw_plateau_history_P12.smt2) is saved. Direct
integer evaluation of the defining raw map, with both intermediate
width checks at every step, certifies membership without trusting Z3.

The two older exact width-19 words returned `unsat` when their entire
words were fixed and a twelfth predecessor was requested. Those are
solver observations, not independently certified nonmembership results.
The new width-20 positive witness suffices to show why excluding just
the old two words would not prove a depth-two theorem for the whole
$\mathcal P_{12}$ class.

## 5. Complete audit of the deepest critical frontier

The frozen [acceptance-aware graph](raw-plateau-acceptance.md) has 42
states and longest critical path seven for base 1634 and image depth
11. Exactly six states lie after seven critical edges: certificate
indices 36 through 41. Reaching any of them has consumed nine folded
pairs and imposed $`s_1,\ldots,s_7=1633`$.

The new audit exhaustively checks every possible next pair at those
six states, using the original exact transition followed by the proved
language-preserving reduction. It also checks both center parities.
Five states have no center and no surviving next pair, so their residual
languages are empty. Only state 38 has any surviving pair. Its full
outer prefix is

```text
[(1,1), (1630,1630), (3,3), (1630,1630), (3,3),
 (1630,1630), (3,3), (1630,1630), (3,2)]
```

Its last high digit is 2. Its complete set of nonrejecting next pairs is

```math
\{(l,l),(l,l+1):33\le l\le850\}.\qquad\text{(11)}
```

There are exactly 1,636 such pairs. None is assumed to have an eventual
accepted completion. At every one of them,

```math
s_8=l+2\in[35,852]<1633.\qquad\text{(12)}
```

All six frontier states reject an empty or one-digit center, and all
1,636 successor states also reject both center parities.

The center enumeration is exact. At depth $d\ge2$, for a raw source
$(x,a,c,p)$ inside a state $(\alpha,\beta,S)$, any possible digit center
has the form

```math
h=2y+a-bc,\qquad e=2h+\alpha-b\beta,\qquad\text{(13)}
```

where y is one of the complete legal matching highs for delayed digit x
in the lower recognizer, and $`0\le h,e<b`$. The audit enumerates these
candidates and then applies the full exact center predicate, including
all lower-center obligations. Empty centers are checked separately.
A direct scan of every base digit at the original six states additionally
checks the compact candidate enumeration there.

**Frontier consequence.** Every accepted stable-endpoint
$\mathcal P_{11}$ word whose first noncritical inner depth is eight must
have drive zero. Combining this with the existing general bound eight
proves a drive-one bound seven. The absence of centers before and after
one extra pair excludes widths 18 through 21 at this frontier, so any
accepted depth-eight word has width at least 22.

This is a finite complete boundary-transition certificate, not a bounded
suffix search used as an emptiness heuristic. It does not decide the
full residual language of state 38, prove depth-eight attainability, or
show that the drive-one bound seven is sharp.

## 6. Focused finite controls and unresolved routes

Every important attempt is preserved in the
[exploration record](../results/raw_plateau_history_exploration.json).
The finite negative solver results below are excluded from the proofs.

- With decision depth eight and eleven predecessors, unpinned width 19
  returned `unsat`; widths 21 and 25 returned `unknown`, under five-second
  solver limits and eight-second process caps.
- Fixing state 38's full nine-pair prefix gave `unsat` at widths 22, 23,
  and 25 with eight-second solver limits, and at width 26 with a
  ten-second limit. Widths 28 and 30 returned `unknown` with ten-second
  limits. Corresponding process caps were eleven and thirteen seconds.
  These do not prove an all-width depth-eight exclusion.
- The twelve-predecessor positive-drive query succeeded. Its matched
  drive-zero query and the sixteen-predecessor positive-drive query
  returned `unknown` under eight-second solver limits and eleven-second
  process caps. No opposite-drive $\mathcal P_{12}$ pair is claimed.
- Adding the correct seed residue to width-19 and width-21
  $\mathcal P_{11}$ queries returned `unknown`. Both unsigned-remainder
  and finite-disjunction encodings were tried, with eight- or ten-second
  solver limits and eleven- or thirteen-second process caps. Their sums
  were widened to prevent bit-vector overflow. No conclusion about the
  joint fixed-history-plus-residue class follows.
- Three one-dimensional initial radial slices checked 8,167 candidates
  with the correct input seed residue. No requested depth-three final
  word was found. The complete slice ranges, fixed coordinates, and
  repeated intersection counts are stated in the artifact; no broader
  absence inference is made.
- An exploratory next-pair audit of additional critical states stopped
  at a 30-second process cap, after complete checks of states 41 down
  through 20. Only the complete six-state frontier audit is used above.

As a separate check of the maximal-history selector, all 817 admissible
base-1634 width-two ancestors were followed for at most 32 raw maps each.
There were 25,774 continuing maps and 465 stable-endpoint input words.
Every recovered residue ancestor was correct; none of these finite
stable examples had decision depth exceeding two. Of the 817 branches,
795 continued through the cap. This small control cannot prove a uniform
depth-two theorem, and does not extend the main seed trajectory.

## 7. Reproduction and independent validation

The [history module](../lychrelf/raw_plateau_history.py) implements the
residue selector, compact center candidates, and bounded controls. The
[generator](../scripts/probe_raw_plateau_history.py) packages the saved
positive model and regenerates the complete frontier and seed controls.
The [independent validator](../scripts/validate_raw_plateau_history.py)
reconstructs the frontier with the separate acceptance oracle, checks the
complete twelve-map chain by integer arithmetic, and independently
replays the finite seed controls with fixed-width scalar reversal. The
[validation report](../results/raw_plateau_history_validation.json)
records source and artifact hashes.

```sh
python3 scripts/probe_raw_plateau_history.py
python3 scripts/validate_raw_plateau_history.py
python3 -m unittest discover -s tests -p 'test_raw_plateau_history.py'
```

Optional rediscovery makes one separately capped SMT call:

```sh
python3 scripts/probe_raw_plateau_history.py --rediscover-witness
```

The existing complete graph, earlier counterexample certificates, proof
documents, and trajectory artifacts remain unchanged. The strongest
unresolved issue is still a seed-specific structural proof of depth two
or a mechanism implying infinite plateau continuation.
