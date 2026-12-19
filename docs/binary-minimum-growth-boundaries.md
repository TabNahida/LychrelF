# Binary minimum-growth returns force constant outer interiors

## 1. Theorem and exact scope

Consider a binary fixed-boundary returning family whose outer digit
prefixes, viewed radially from either end, stabilize as its growth
parameter increases. This includes the repository's families with fixed
finite boundaries and growing repeated words, with arbitrary word periods
and arbitrary additional middle regions. Let a return have temporal
period $p$ and total numeral-length growth $g$.

**Theorem.** If $g=p/2$, then every recurring phase has constant digits
in each outermost growing interior. More precisely, its limiting outside
tails alternate between the following two pairs:

| Outgoing overflow | Low-side radial tail | High-side radial tail |
| ---: | --- | --- |
| 0 | $0000\ldots$ | $101111\ldots$ |
| 1 | $101111\ldots$ | $110000\ldots$ |

All words in this table are read **from the outside toward the middle**.
Thus after the first two radial positions the paired digits are exactly
$(0,1)$ and then $(1,0)$. There is no exterior-boundary-width limit,
temporal-period limit, or interior-word-period limit.

Consequently a binary return with a genuinely nonconstant outer periodic
interior must satisfy

$$
\boxed{p\text{ is even},\qquad g\ge p/2+1.}                     \tag{1}
$$

This eliminates the exact minimum-growth route for both surviving
nonconstant width-three binary bulk components. It does not eliminate
their faster routes. It also does not assert that an arbitrary trajectory
with asymptotic growth rate $1/2$ eventually alternates: infinitely many
extra overflows could have zero density. Equality here concerns a finite
return, where every excess overflow has a nonnegative integer count.

A related statement applies without any family or return assumption:
if a positive binary trajectory eventually has strictly alternating
overflow bits, then for every fixed local width its two outside blocks
eventually equal the corresponding pair in the table. This is convergence
of each fixed outside prefix; it does not specify the entire growing
middle or prove that the trajectory avoids palindromes.

## 2. Equality in the endpoint lower bound forces alternation

After one binary reverse-and-add step, the only possible endpoint pairs
are

$$
A=(\text{low},\text{high})=(0,1),\qquad B=(1,1).
$$

Every edge switches $A$ and $B$. At $B$ overflow is compulsory. At $A$
either overflow bit is possible. A closed endpoint walk therefore has
even length $p$, visits each endpoint state $p/2$ times, and satisfies

$$
g=p/2+\#\{\text{overflow edges starting at }A\}.                \tag{2}
$$

Equality $g=p/2$ forces every outgoing edge at $A$ to have overflow zero.
The overflow word is then strictly alternating. This deduction uses the
exact endpoint labels, rather than only the numerical lower bound.

## 3. Six recurrent local states at every width

Let $m\ge4$, and put $P=2^{m-2}$. A local state is $(\epsilon,X,Y)$:
$X$ is the value of the last $m$ digits, $Y$ is the value of the first
$m$ digits, and $\epsilon$ is the required outgoing overflow bit. Let
$q\in\{0,1\}$ be the incoming carry from the middle into the high block.
Fixed-width reversal is denoted by $R_m$. The complete necessary local
transition is

$$
U=X+R_m(Y),\qquad V=Y+R_m(X)+q,\qquad
\delta=[V\ge2^m],
$$

$$
X'=U\bmod2^m,\qquad
Y'=\begin{cases}V,&\delta=0,\\\lfloor V/2\rfloor,&\delta=1.
\end{cases}                                                     \tag{3}
$$

For alternating paths retain only $\delta=\epsilon$ and change the
phase to $1-\epsilon$. All carry choices remain unrestricted. The
following table is the **complete** recurrent state set of this graph,
for every $m\ge4$:

| Name | Phase | $X$ | $Y$ | $R_m(X)$ | $R_m(Y)$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| $A_m$ | 0 | $0$ | $3P-1$ | $0$ | $4P-3$ |
| $B_m$ | 0 | $2P$ | $3P-1$ | $1$ | $4P-3$ |
| $C_m$ | 0 | $3P$ | $3P-2$ | $3$ | $2P-3$ |
| $D_m$ | 1 | $P-3$ | $3P+1$ | $3P-4$ | $2P+3$ |
| $E_m$ | 1 | $2P-3$ | $3P$ | $3P-2$ | $3$ |
| $F_m$ | 1 | $4P-3$ | $3P$ | $3P-1$ | $3$ |

The complete recurrent carry-labelled edge set is

$$
\begin{aligned}
A_m&\xrightarrow{\delta=0,\ q=1}F_m,
&F_m&\xrightarrow{\delta=1,\ q=0}A_m,\\
B_m&\xrightarrow{\delta=0,\ q=0}E_m,
&E_m&\xrightarrow{\delta=1,\ q=0\text{ or }1}B_m,\\
C_m&\xrightarrow{\delta=0,\ q=0}D_m,
&D_m&\xrightarrow{\delta=1,\ q=0}C_m.
\end{aligned}                                                    \tag{4}
$$

Substitution proves that these edges exist. Proving that no other
recurrent states exist requires the induction below; the displayed
cycles alone would not establish completeness.

### 3.1 Base case and the exploratory observation

Complete local enumeration at width four has 256 phase/block states
and 256 carry-labelled edges satisfying the required overflow. Removing
edges between strongly connected components leaves exactly the six
states and seven edges in (4). The independent validator regenerates
this full base case directly.

The initial exploratory recurrence counts at widths one through four
were respectively $(2,3),(2,2),(4,5),(6,7)$, where each pair gives
vertices and carry-labelled edges. The six/seven pattern persisted
through width 24. That finite observation suggested the formulas but
is not used as an all-width proof.

### 3.2 Exact word formulas for the reversal table

Each entry is represented by a fixed prefix, a constant repeated digit,
and a fixed suffix. For example,

$$
P-3=00\,1^{m-4}\,01,\qquad
3P+1=11\,0^{m-3}\,1.
$$

Here the right-hand sides are fixed-width binary words. Reversing the
displayed words gives $3P-4$ and $2P+3$, respectively. More generally,
if a word is $U d^{m-|U|-|V|}V$ with $d\in\{0,1\}$, then

$$
\operatorname{val}(U d^{m-|U|-|V|}V)
=(\operatorname{val}(U)+d)2^{2-|U|}P
 +\operatorname{val}(V)-d2^{|V|}.                               \tag{5}
$$

Interchanging and reversing the fixed prefix and suffix proves every
reversal formula in the table. The longest combined fixed prefix and
suffix has length four, so all repeated exponents are nonnegative for
$m\ge4$. No interpolation from finitely many numeric words is used.

### 3.3 Complete symbolic lifting from width $m$ to $m+1$

Every larger recurrent state projects to a recurrent state at the
previous width. Starting from a row $(\epsilon,X,Y)$ of the six-state
table, its four candidate extensions are

$$
\widetilde X=X+4aP,\qquad \widetilde Y=2Y+z,
\qquad a,z\in\{0,1\}.                                          \tag{6}
$$

Their reversals obey the exact identities

$$
R_{m+1}(\widetilde X)=2R_m(X)+a,\qquad
R_{m+1}(\widetilde Y)=4zP+R_m(Y).                               \tag{7}
$$

Thus every sum in (3), now with modulus $8P$, is affine in $P$.
The incoming carry projected onto the old high block is

$$
\widehat q=\lfloor(a+z+q)/2\rfloor.                             \tag{8}
$$

Retain only edges whose complete projection is one of (4). This loses
no larger closed walk: its projected edges themselves lie on a closed
walk at width $m$.

There are 24 candidate vertices and 48 source/carry cases. For each low
or high sum $SP+C$, the certificate supplies a quotient $j\in\{0,1\}$
and checks

$$
S-8j\ge0,\quad4(S-8j)+C\ge0,
$$

$$
8-(S-8j)\ge0,\quad4\bigl(8-(S-8j)\bigr)-C>0.                 \tag{9}
$$

These four inequalities imply
$0\le(S-8j)P+C<8P$ for every $P\ge4$. The 96 such range checks
therefore fix every low carry and overflow for the entire induction
domain. The high slope is even, so overflow division by two gives an
affine expression with the constant rounded down independently of $P$.

Every resulting target is compared against all projected-compatible
candidates. Identical coefficients match for every $P$. If coefficients
differ, simultaneous affine equality can occur at at most one rational
value of $P$; every such possibility is checked explicitly. None occurs
at $P\ge4$. This avoids assuming that coefficient mismatch excludes an
accidental numeric match at a particular width.

The complete symbolic lifted graph has 28 projected edges. Its recurrent
part has six vertices and seven edges. The six surviving extensions,
indexed by old row and new digit pair $(a,z)$, are

| New row | Old row | $a$ | $z$ |
| --- | --- | ---: | ---: |
| $A_{m+1}$ | $A_m$ | 0 | 1 |
| $B_{m+1}$ | $A_m$ | 1 | 1 |
| $C_{m+1}$ | $B_m$ | 1 | 0 |
| $D_{m+1}$ | $E_m$ | 0 | 1 |
| $E_{m+1}$ | $F_m$ | 0 | 0 |
| $F_{m+1}$ | $F_m$ | 1 | 0 |

Their coefficients are exactly those of the six-state table with
$P$ replaced by $2P$, and their edges are exactly (4). This proves
the complete recurrent classification at every width by induction.

## 4. Coherent projections eliminate four of the six states

The six recurrent states at a single width cannot all be the outer
blocks of a returning family. A family must extend coherently to every
larger fixed local width. From the last table the one-layer projection is

$$
(A,B,C,D,E,F)\longmapsto(A,A,B,E,F,F).                           \tag{10}
$$

Two layers give

$$
(A,B,C,D,E,F)\longmapsto(A,A,A,F,F,F).                           \tag{11}
$$

Fix any $m\ge4$. Choose the family parameter large enough that every
phase has at least $2(m+2)$ digits and its first and last $m+2$ digits
have stabilized. The full return gives a closed walk in the width
$m+2$ alternating local graph. Projecting two layers by (11) forces
the width-$m$ blocks to be $A_m$ at overflow-zero phases and $F_m$ at
overflow-one phases. Since this holds for every fixed $m$, their limiting
tails are exactly those in Section 1. A nonconstant periodic outer word
would disagree at a finite radial position, giving a contradiction.

For an eventually alternating actual trajectory, fix $m+2$ similarly
after the numeral becomes long enough. An infinite path in its finite
local graph eventually stays within a strongly connected component;
there are only finitely many edges between different components along
that path. The same two-layer projection then forces $A_m,F_m$ forever
after some time depending on $m$. This proves the separate prefix
convergence statement without claiming a uniform time for all widths.

## 5. Consequences for constructive searches and failed shortcuts

The two surviving binary nonconstant width-three bulk components admit
alternating bulk cycles and have endpoint-compatible mean intervals
starting at $1/2$. Synchronizing only a fixed number of outside digits
also leaves such cycles. The obstruction is not an improved scalar
lower bound on those finite products; it is the **coherence of their
extensions to all widths**, established by the exact induction.

This failed filtering route has a uniform explanation. The artifact
stores an exact twelve-step alternating bulk cycle in each of the two
components, with every carry label. At every $m\ge4$, either cycle can
be synchronized with the genuine exterior cycle $A_m\leftrightarrow F_m$
by overflow alone; projection handles smaller widths. Therefore the
unrestricted overflow-only exterior/bulk product remains nonempty at
**every** finite local width for both binary components. Further widening
that particular filter cannot eliminate either entire component.
The missing condition is agreement of the periodic digits and carries
with the true exterior tails, not another overflow-word restriction.

The four extra states $B_m,C_m,D_m,E_m$ illustrate the failed shortcut.
Each belongs to a valid short local cycle for every width, but they
cannot extend recurrently through two more layers while preserving
the same outer blocks. Treating a recurrent state at one arbitrary
width as an infinite boundary would falsely keep them.

The known certified four-step binary constant-run family passes the
classification: the exterior state with zero-overflow phase has suffix
zeros and prefix $101111\ldots$, and its other phase has the $F_m$
tails. Literal checks use the previously certified template

$$
101\,1^k\,101\,0^k\,000.
$$

The theorem does not constrain its finite center or establish a complete
classification of centers. It therefore does not duplicate the separate
positive-core construction problem.

For a balanced three-digit-word return that adds $s\ge1$ copies on
each side, the total growth is $g=6s$. Combining (1) with the certified
binary upper bound $g\le4p/5$ gives

$$
2\left\lceil\frac{15s}{4}\right\rceil
\le p\le12s-2,\qquad p\text{ even}.                            \tag{12}
$$

For $s=1$, the remaining first targets are precisely $(p,g)=(8,6)$ and
$(10,6)$. No boundary or center construction for them is asserted here.
The earlier capped exact-interface search still supplies only its
stated finite-width exclusions for these faster cases.

## 6. Independent audit and reproduction

The implementation is
[binary_minimum_growth.py](../lychrelf/binary_minimum_growth.py), with
a [generator](../scripts/certify_binary_minimum_growth.py) and an
[independent validator](../scripts/validate_binary_minimum_growth.py).
The validator imports no package implementation. It uses the independent
Tarjan routine from the earlier local-obstruction audit, rebuilds the
complete width-four graph, derives the word/reversal coefficients from
geometric sums, verifies all affine range and equality conditions, and
reconstructs the symbolic lift and its coherent projections.

The [certificate](../results/binary_minimum_growth_boundaries.json) and
[audit](../results/binary_minimum_growth_boundaries_validation.json) retain:

- the complete 256-vertex, 256-edge base case;
- 24 symbolic lift candidates and all 96 affine quotient checks;
- 112 target-equality checks, including every isolated-root possibility;
- the 28-edge lifted graph and exact six-vertex/seven-edge recurrent part;
- the two-layer projection that leaves only $A_m,F_m$;
- two twelve-step alternating bulk cycles, checked against independently
  regenerated complete binary bulk components;
- 72 supplemental literal word/reversal checks through width 127.

Three focused tests compare the complete local graphs at widths four
through six with the formula, check the symbolic induction, and verify
that the previously certified positive family has exactly the forced
tails. The all-width proof is the affine induction and projection argument;
the finite literal checks are independent audits of its implementation.

```bash
python3 scripts/certify_binary_minimum_growth.py
python3 scripts/validate_binary_minimum_growth.py
python3 -m unittest tests.test_binary_minimum_growth -v
```

No new nonconstant positive family was produced. The completed advance
is an arbitrary-width obstruction at the exact minimum binary return
rate, valid for every outer word period.
