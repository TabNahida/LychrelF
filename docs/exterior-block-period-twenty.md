# A block-lift induction excluding the base-six period-twenty one-run cycle

**English** · [简体中文](exterior-block-period-twenty.zh-CN.md) · [Topic index](topics.md)

## 1. Result and precise scope

There is no base-six one-constant-run boundary cycle of period twenty,
at any finite boundary width. The proof goes beyond the previously
classified endpoint words: it tracks successively longer leading and
trailing digit blocks and then proves their structure for every block
width by an exact affine induction.

For a nonextreme bulk digit, the earlier restrictions are
$4\mid p$, $5\mid g$, and $p/3\le g\le p/2$. At $p=20$ these leave
only $g=10$. The block induction shows that such a return forces
arbitrarily long *opposite* extreme-digit runs at paired radial depths:
one side is all zeros and the other all fives. A common constant bulk
digit cannot satisfy that requirement.

Together with the existing exclusions at periods four, eight, twelve,
and sixteen, and the separate exclusion of extreme one-run boundary
cycles, the new necessary conditions are

```math
\boxed{p\ge24,\qquad4\mid p,\qquad5\mid g,
       \qquad p/3\le g\le p/2.} \qquad\text{(1)}
```

At period twenty-four these filters permit only $g=10$. Its existence
is not decided here. The proof does not exclude complementary growing
runs, more general repeated blocks, or arbitrary base-six Lychrel
trajectories. No new Lychrel number is claimed.

## 2. From one endpoint digit to paired blocks

Fix a block width $m$ and let $B=6^m$. For a sufficiently long canonical
integer, let $`X\in[0,B)`$ be its low $m$-digit block and
$`Y\in[B/6,B)`$ its high $m$-digit block. Both are numerical block values;
leading zeros in $X$ are retained by fixed-width reversal $R_m$.
Let $`h\in\{0,1\}`$ be the carry entering the high block from the middle.
The exact block equations are

```math
L=X+R_m(Y),\qquad S=Y+R_m(X)+h,
```

```math
X'=L\bmod B,\qquad \delta=[S\ge B],\qquad
Y'=\begin{cases}S,&\delta=0,\\
\lfloor S/6\rfloor,&\delta=1.\end{cases} \qquad\text{(2)}
```

For an overflow, the sum of the top blocks has $m+1$ digits. Taking its
first $m$ digits therefore drops the lowest digit, explaining the floor
in (2). There is no extra unknown digit in this rule. The middle is
overapproximated only by allowing either $h$.

Any actual integer of length at least $2m$ supplies a transition in (2).
For a fixed-boundary one-run family, choose its run parameter large
enough that the high and low blocks are disjoint and fixed at all
twenty phases. Its return gives a closed walk of length twenty, with
total overflow ten, in this block graph.

### 2.1 Exact lifting by one paired digit

Suppose the width-$`m`$ state is $(X,Y)$. Every width-$`(m+1)`$ extension is

```math
\widehat X=X+u6^m,\qquad \widehat Y=6Y+v,
\qquad u,v\in\{0,1,2,3,4,5\}. \qquad\text{(3)}
```

If its innermost high carry is $h$, the carry entering the old high
block is

```math
h_{\mathrm{old}}=\left\lfloor\frac{u+v+h}{6}\right\rfloor. \qquad\text{(4)}
```

Indeed, the new lowest column of the high block adds $v+u+h$; its
outgoing carry is exactly (4). Projection of a state is

```math
\pi_m(\widehat X,\widehat Y)
 =(\widehat X\bmod6^m,\lfloor\widehat Y/6\rfloor).
```

Equations (2)--(4) show that a width-$`(m+1)`$ transition projects to the
corresponding width-$`m`$ transition with the same overflow bit and high
carry (4). Thus every wider closed twenty-step walk projects to a
closed twenty-step walk at every smaller width.

### 2.2 Keeping only edges on twenty-step closed walks

In any finite directed graph, an edge $s\to t$ occurs on a closed walk
of length twenty exactly when there is a directed path of length
nineteen from $t$ back to $s$. This is tested by exact Boolean
reachability. All other edges may be removed.

Removing these edges preserves every closed twenty-step walk, because
each edge on such a walk has the required return path. It cannot create
a new walk because only edges are removed. The operation does not
require the walk's primitive period to be twenty; periods two, four,
five, and ten must also be retained when they repeat to length twenty.

Start at the certified one-digit zero-cost graph for $g=p/2$. At each
new width, enumerate all 36 paired extensions of every retained state,
all two high carries, retain only transitions whose projections are
retained old edges, and apply the twenty-step test again. By induction,
this loses no compatible maximal-growth twenty-step block walk.

This is a projection-based structural reduction. It does not expand
182 independent forward radial graphs.

## 3. The finite block calculation

The complete retained graphs have the following sizes:

| Block width | States | Labelled edges |
| ---: | ---: | ---: |
| 1 | 10 | 17 |
| 2 | 42 | 71 |
| 3 | 4 | 5 |
| 4 | 15 | 25 |
| 5 | 28 | 41 |
| 6 | 96 | 164 |
| 7 | 152 | 230 |
| 8 | 172 | 275 |
| 9 | 380 | 647 |
| 10 | 854 | 1,402 |
| 11 | 1,192 | 1,908 |
| 12 | 1,356 | 2,148 |
| 13 | 1,356 | 2,148 |
| 14 | 1,356 | 2,148 |

All graph nodes and edges through width fourteen are stored. The
independent validator regenerates every extension and every retained
edge; it does not treat graph counts or checksums as evidence of closure.

### 3.1 Three digits already reduce 182 patterns to two

At width three the states, written as `(low block, high block)` in
base-six digits, are

```math
(214,522),\quad(443,133),\quad(314,522),\quad(543,133).
```

They form two two-cycles. The edges are

| Source | Target | Overflow | Incoming high carry |
| --- | --- | ---: | --- |
| $(214,522)$ | $(443,133)$ | 1 | 0 or 1 |
| $(443,133)$ | $(214,522)$ | 0 | 1 |
| $(314,522)$ | $(543,133)$ | 1 | 0 |
| $(543,133)$ | $(314,522)$ | 0 | 0 |

Hence every twenty-step overflow word must alternate. The previous
182 bulk-aligned endpoint representatives reduce to the two alternating
alignments. This alone does not settle the interior, since deeper
digits can have a longer temporal period than the exterior blocks.

## 4. The observed insertion and why finite agreement is insufficient

The width-twelve graph has six possible pairs of outer six-digit
blocks. Each class selects a complementary insertion pair:

| Low outer six digits, most significant first | High outer six digits | Insert on low side | Insert on high side |
| --- | --- | ---: | ---: |
| `003443` | `133535` | 0 | 5 |
| `025443` | `133502` | 0 | 5 |
| `031214` | `522125` | 0 | 5 |
| `235214` | `522423` | 5 | 0 |
| `543214` | `522240` | 5 | 0 |
| `552443` | `133430` | 5 | 0 |

Inserting the selected digit at radial depth six on each side maps all
1,356 width-twelve states bijectively onto the width-thirteen states.
The same map preserves all 2,148 edges, including both overflow and
high-carry labels. Two insertions similarly reproduce the independently
computed width-fourteen graph.

Repeated finite size agreement would not establish an induction.
An initial unfiltered cyclic lift reached 55,439 states at width twelve;
retaining only twenty-step cycle edges was the effective reduction.
Subsequent exploratory widths showed stable counts, but those counts
are not used as an infinite certificate. The next sections prove that
the entire extension-and-pruning operation commutes with insertion for
all remaining widths.

## 5. Exact affine templates

Consider a fixed-width word value $V$, with an insertion point above
its lowest $r$ digits. Write

```math
V=P6^r+S,\qquad0\le S<6^r.
```

Insert $n$ copies of an extreme digit $`q\in\{0,5\}`$ and put $Q=6^n$.
The new word value is

```math
V_n=P6^rQ+q6^r\frac{Q-1}{5}+S
   =A Q+C,
```

```math
\boxed{A=(P+q/5)6^r,\qquad C=S-(q/5)6^r.} \qquad\text{(5)}
```

These coefficients are integers because $`q/5\in\{0,1\}`$.
In particular,

```math
A\in6^r\mathbb Z,\qquad -6^r\le C<6^r. \qquad\text{(6)}
```

Fixed-width reversal reverses the fixed word and moves the insertion
point from low depth $r$ to low depth $w-r$, where $w$ is the original
word width. The repeated digit remains $q$. Formula (5) therefore
also gives the reversed affine coefficients exactly, without fitting
sample integers.

For a width-twelve base state, insert $n$ paired digits at depth six.
Then extend it by an arbitrary new inner pair $(u,v)$ as in (3).
There are $1356\times36=48,816$ candidate templates at total width
$13+n$. Their low insertion point has low depth six and their high
insertion point has low depth seven. Every state template and its
fixed-width reversal are affine in the same $Q$.

Distinct templates remain distinct for every $n$: deleting the inserted
run at the specified depth recovers their distinct width-thirteen base
words. Every extension of a retained width-$`(12+n)`$ state occurs among
these templates.

## 6. Certifying every transition uniformly for n >= 2

### 6.1 Carries cannot change later

For each candidate and each high carry $h$, the two block sums have
the form $AQ+C$. Their modulus is $6^{13}Q$. Compute their quotient
$`e\in\{0,1\}`$ at $Q_0=36$, corresponding to $n=2$, and set
$a=A-e6^{13}$.

The following four integer inequalities prove the same quotient for
every real $Q\ge36$, and therefore for every $Q=6^n$, $n\ge2$:

```math
a\ge0,\quad36a+C\ge0,\quad
6^{13}-a\ge0,\quad36(6^{13}-a)-C>0. \qquad\text{(7)}
```

They say exactly $`0\le aQ+C<6^{13}Q`$. All 195,264 sum/carry checks
pass. Thus the low quotient and the overflow bit are fixed throughout
the parameter domain.

After removing the low quotient, the low output is affine. For an
overflowing high output, its slope is divisible by six, so

```math
\left\lfloor\frac{AQ+C}{6}\right\rfloor
 =(A/6)Q+\lfloor C/6\rfloor. \qquad\text{(8)}
```

Consequently every candidate transition has exact affine output
coefficients for all $n\ge2$.

### 6.2 Excluding accidental template matches

Checking equality of affine coefficients is not enough unless one
also excludes an unmatched output coinciding with a candidate at some
isolated large parameter. Here an integer lattice bound does that.

All candidate slopes and all output slopes, in either coordinate,
are multiples of $6^6=46,656$. The only division in (8) takes a high
slope divisible by $6^7$ to this same lattice. From (6), adding at most
two constants and a carry gives output/candidate constant differences
strictly smaller in absolute value than

```math
3\cdot6^7=839,808.
```

If their slopes differ, the slope contribution to their difference at
$Q\ge36$ has absolute value at least

```math
36\cdot6^6=1,679,616>839,808. \qquad\text{(9)}
```

It cannot be cancelled by the constant difference. If slopes agree,
their values agree exactly when their constants agree. Thus for every
$n\ge2$, numeric target membership is equivalent to exact equality
of the affine coefficient pair in both coordinates. There are no
isolated exceptional large widths hidden by the symbolic comparison.

### 6.3 The finite template graph is invariant

Enumerate all 48,816 candidates and both possible high carries. Apply
(7)--(9), match output coefficient pairs, and check the projected old
edge with carry $(u+v+h)//6$. This constructs exactly 77,328 labelled
candidate edges. The graph is independent of $n\ge2$.

The same nineteen-step return test used in the finite calculation
retains exactly 1,356 candidate templates and 2,148 edges. They are
precisely the width-thirteen insertion image of the width-twelve graph.
For each retained state, the affine coefficients $(A',C')$ of its
candidate template satisfy

```math
\boxed{A'=6A,\qquad C'=C} \qquad\text{(10)}
```

relative to its width-twelve insertion ancestor, in both coordinates.
This is one additional insertion: $A'6^n+C'=A6^{n+1}+C$.
The labelled edges agree as well.

The insertion class is consistent under this inverse mapping. Appending
an innermost digit and inserting at depth six both leave the outer six
digits unchanged. The selected candidate and its recovered width-twelve
ancestor therefore have the same class in the six-row table and the
same pair $(q,5-q)$. Both the generator and independent validator check
this equality explicitly before applying (10).

### 6.4 The induction

The width-fourteen graph was regenerated by ordinary finite block
lifting and equals two insertions into the width-twelve graph. This is
the base case $n=2$.

Assume the width-$`(12+n)`$ retained graph is the $n$-insertion image,
where $n\ge2$. Section 5 lists every possible next extension. Sections
6.1--6.3 prove that its exact candidate graph and twenty-step pruning
are independent of $n$ and yield precisely the $(n+1)$-insertion image.
Thus the statement holds at width $13+n$.

By induction, the graph description holds for every width $m\ge14$.
This is a uniform arithmetic proof, not extrapolation of the finite
graph sizes.

## 7. Contradiction with a single constant bulk

For every $m\ge14$, every retained width-$`m`$ state has $m-12$ inserted
pairs at radial depths

```math
6,7,\ldots,m-7.
```

Each pair is either $(0,5)$ throughout the inserted interval or
$(5,0)$ throughout it, as selected by the outer six-digit class. In
particular, the two digits are unequal at every such depth.

Suppose a one-run family $`N(k)=[U d^{k+s} V]_6`$ had a period-twenty
return. Choose a radial depth $j\ge6$ beyond both fixed words $U,V$.
Choose a block width $m\ge j+7$, and then choose $k$ sufficiently large
that both width-$`m`$ blocks lie within the fixed ends plus the growing
run and remain disjoint. At depth $j$, both sides of the word then
have digit $d$.

The twenty-step return gives a retained block closed walk at width
$m$. The induction requires those same paired digits to be $(0,5)$ or
$(5,0)$, contradicting their equality. Therefore no such family exists.
There is no upper bound on $`|U|`$ or $`|V|`$ anywhere in this argument.
An eventual boundary cycle after a finite preperiod is covered by
starting the argument at its first recurring phase.

## 8. Artifacts and independent audit

The implementation is
[`exterior_block_lift.py`](../lychrelf/exterior_block_lift.py).
The certificate
[`exterior_block_twenty_certificate.json`](../results/exterior_block_twenty_certificate.json)
stores all fourteen complete retained graphs, the six insertion classes,
all scope conditions, and the uniform induction counts.

The independent validator imports no implementation from `lychrelf`.
It reconstructs the initial endpoint graph, regenerates every finite
extension, and uses a separate trimming and Boolean-reachability method
to select the twenty-step edges. It then independently rebuilds every
affine candidate, verifies carry stability and the no-collision bound,
and checks the inductive base and step.

The audit passed:

- 14 complete finite block graphs;
- 203,652 finite candidate states and 326,916 finite candidate edges;
- 48,816 uniform affine candidate templates and 77,328 candidate edges;
- 195,264 uniform carry-range checks;
- exact width-fourteen base and labelled insertion-step equality.

The result and source checksum are saved in
[`exterior_block_twenty_validation.json`](../results/exterior_block_twenty_validation.json).

A separate [mathematical review](exterior-block-period-twenty-review.md)
checks projection in both overflow branches, pruning completeness, the
affine collision bound, insertion-class consistency, and the quantifiers
in the arbitrary-boundary contradiction. It also supplies supplementary
literal-column and explicit-walk checks and finds no remaining gap.

```bash
python3 scripts/certify_exterior_block_twenty.py
python3 scripts/validate_exterior_block_twenty.py
python3 -m unittest tests.test_exterior_block_lift
```

Tests compare the block transition with direct integer reverse-and-add
in bases three, four, and six, check that the temporal pruning removes
wrong-length cycles, verify the three-digit alternating reduction, and
reject a corrupted graph in the insertion certificate.
