# Arithmetic tensor geometry of a family of ordinary Lychrel seeds

**English** · [简体中文](atg-carry-cuts.zh-CN.md) · [Topic index](topics.md)

## 1. What the tensor tests

Let $b=2^m$, $m\ge1$, and $N=b^2=4^m$. Keep the fixed ends and
core of $A_2$ or $D_2$ in the [power-of-two construction](power-of-two-family.md).
Insert $k$ ordered pairs immediately inside the two end digits on
each side. Read the pairs from outside in. The predicate below
is **membership in a particular certified set of Lychrel numbers**.

During the next $m$ additions require no overflow and the baseline
boundary carries at both edges of the strip. They are zero on
the low side and one on the high side. At time $m$ require all
reflected strip sums to equal $b-1$. The next addition reaches
$D_{k+2}$ or $A_{k+3}$ respectively. This is precisely the set
analyzed in [the binomial tree theorem](power-of-two-preimages.md).
Lengths are $2k+9$ and $2k+10$. Use a zero-one table for this
predicate. A site receives a block of consecutive pairs or several
such blocks. The table is a tensor in the corresponding standard
bases. Replacing each pair by its sum only duplicates or selects
coordinates, so either alphabet gives the same exact ranks.

**Main results.**

* The cut after $a$ pairs with $d$ pairs remaining has exact matrix
  rank, over **every field**,

  $$R_m(a,d)=[x^a y^d]\frac{(1+x^2y^2+xy^3+x^3y)^m}{(1-x)(1-y)}.$$

  It reaches $N$ exactly when $\min(a,d)\ge3m$.
* Every interior block of length at least $4m$ can realize **each
  of the $N^2$ matrix units** by selecting one input word. A block
  of length $4m-1$ fails. Both uniform length thresholds are sharp.
* Split the strip into $3r+1$ consecutive blocks, $r\ge1$, with
  sites $A,B,C,A,B,C,\ldots,A$. Allow the two end blocks length
  at least $3m$, all others at least $4m$. The predicate tensor
  and $r$ copies of the triangle of three independent size-$`N`$
  wires transform to each other by local linear maps. For a unit
  equilateral triangle, its arithmetic tensor geometry (ATG)
  price is exactly **$6mr$**. Section 5 gives a stable lower bound
  for sums of different networks even in the presence of two
  kinds of error.

The first two statements and the two explicit transformations
are elementary. The price and the simultaneous error conclusion
use the [ATG preprint, December 11 edition](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
This separates the combinatorial deductions from reliance on the
preprint. No claim about all Lychrel integers, general algorithms'
running times or the trajectory of 196 follows.

## 2. Partial bijections and exact distances

Use the [carry states](power-of-two-preimages.md#4-a-tree-with-a-carried-binary-word)
$(E,c)$ with both words in $\mathbb F_2^m$. Addition below is xor
when applied to masks. Put $`P_t=\{0,\ldots,t-1\}`$, treating a subset
as its mask. From $(E,c)$ choose any $t$ with $E\subseteq P_t$.
The edge goes to
```math
(E',c')=(P_t+E,\ c+E'),\qquad
q=b-1+b\sum_{i<t}(2c'_i-1)2^{-i-1}. \qquad\text{(1)}
```
The label $q$ is the initial sum at that pair. The start and
accepting state is $(0,0)$. If $q=b-1$, then $t=0$. Otherwise
$`t=m-v_2(|q-b+1|)`$ since the numerator of the signed sum over
denominator $2^t$ is odd. For a fixed label, either endpoint
therefore determines the other. Every word acts as a partial
bijection on the $N$ states.

Write $\nu(E)$ for the number of nonzero coefficients in the
basis $`P_1,\ldots,P_m`$. In the tree after forgetting $c$,
a nonempty $E$ has one parent, obtained by adding $P_t$ with
$t=1+\max E$. This removes the largest nonzero basis coefficient.
The shortest path from the empty set to $E$ thus has length $\nu(E)$.
Let $f(E)$ be the xor of the successive destination masks on
that path. In reverse order the corresponding xor is $f(E)+E$.

An immediate backtrack across the edge with index $t$ toggles
$P_t$ in the low word. Every tree walk reduces to its simple
path by removing such backtracks and root loops. Thus the distances
from and to the full root are exactly
```math
d_+(E,c)=\nu(E)+2\nu(c+f(E)),\qquad
d_-(E,c)=\nu(E)+2\nu(c+f(E)+E). \qquad\text{(2)}
```
For necessity each needed basis bit takes at least one backtrack.
For sufficiency perform them all at the empty mask, where every
$t$ is available. A loop at the full root pads either path to any
greater length.

Let $z=c+f(E)$. Each pair of prefix-basis coefficients of $(E,z)$
contributes independently one of
$(0,0),(2,2),(1,3),(3,1)$ to $`(d_+,d_-)`$. This gives the numerator
of the claimed rank series. A left word of length $a$ ends at a
unique state if defined. A right word of length $d$ can end at the
root from at most one state. Consequently the matrix, up to zero
rows and columns, is a disjoint union of nonempty all-ones rectangles,
one per state with $d_+\le a$ and $d_-\le d$. Its rank counts those
states. Taking the two cumulative sums supplies the denominator.
Both maxima in (2) are $3m$. Even one missing step on just one side
loses a dimension, for instance $R_m(3m-1,3m)=N-1$.

This also proves optimality for an exact linear transfer computation
in that order. A factorization through a space of dimension $s$
has cut rank at most $s$. Conversely the live states at the cut
give a factorization with precisely that dimension.

## 3. Forcing every interior matrix unit

A label of lifetime $t$ determines the first $t$ bits of $c'$ in
(1). Indeed after multiplying the signed sum by $2^t$ one obtains
twice the unsigned binary value of those bits minus $2^t-1$.
Consider two consecutive moves, at least one of lifetime $m$.
Write their successive low words as $`c_0,c_1,c_2`$ and their
lifetimes as $t,u$.

If $t=m$, then $c_1$ is known and $c_2$ is known on $P_u$.
Their xor is $E_2$, which is zero outside $P_u$. This fixes both
moves by (1). If $u=m$, then $c_2$ is known and $c_1$ is known
on $P_t$. On its complement $E_1=0$, hence $`E_2=P_m+E_1`$ is one
there. Again both moves are fixed. Partial bijectivity extends
uniqueness through the whole block. Any legal block of at least
two moves containing a lifetime-$`m`$ edge thus has one possible
ordered pair of endpoints.

To obtain such a word from $(E,c)$ to $(F,h)$, go to the empty
mask by the tree path, correct the low word by excursions with
prefix sum $c+f(E)+E+h+f(F)$, then follow the tree path to $F$.
The length is at most $m+2m+m=4m$. If the index $m$ is unused,
each of the three relevant basis weights is at most $m-1$.
There is room to insert two excursions with index $m$, costing
four moves and having no net effect. Pad to any desired length
at least $4m$ by loops at the empty mask. Each chosen sum admits
an actual ordered digit pair, so this gives a coordinate selection.

For sharpness choose $`E=P_1+\cdots+P_m`$ of tree depth $m$.
An odd walk returning to the same $(E,c)$ must visit the empty
mask to use its loop. Each index $1,\ldots,m$ is then used at
least once in a backtrack after tree reduction, since all edges
on the path to the empty mask must be crossed in both directions.
For the net change to be zero every such index must occur an even
number of times among the backtracks. This needs at least $4m$
nonloop moves and one loop. The diagonal entry at length $4m-1$
is therefore always zero, even in the linear span of all word
matrices.

## 4. A triangle inside actual digit strings

At an end block, choose one word per possible adjacent state.
Equation (2) ensures existence at length $3m$ and the partial
bijections ensure uniqueness of the adjacent state. At every
internal block choose one word per ordered state pair as in
Section 3. The selected subarray of the predicate is one exactly
when every pair of adjacent blocks specifies the same label at
their common cut. Therefore each cut gives an independent equality
wire of dimension $N$, with sites grouped as stated in Section 1.
For $r=1$ the selected tensor has the form
```math
Y=\sum_{i,j,k=1}^{N}e_{ki}^{A}\otimes e_{ij}^{B}\otimes e_{jk}^{C}.
```
Here $A$ receives the outermost and innermost blocks together.
For $r$ rounds there are $r$ wires of each type, giving
$Y^{\otimes r}$ after local permutations. The inverse direction
is also a tensor restriction. At each block send an endpoint
basis vector, or an ordered endpoint pair, to the sum of the
basis vectors for all local words with those endpoints. Contracting
the independent shared labels counts one for every legal full
word and zero otherwise by determinism from the root. Blocks at
the same site use the tensor product of their local maps.

In particular the exact value at any planar placement is
```math
2mr\bigl(|A-B|+|B-C|+|C-A|\bigr)
```
for every compatible ATG functional normalized on binary wires.
This follows by the two restrictions and the wire law of the
[planar theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L266).
The full predicate need not be a subgroup tensor. Its selected
array is a product of shared indices, exactly the required type.
For a unit equilateral triangle the value is $6mr$.

## 5. What single cuts miss

At the triangle let $Z$ be the sum of $s\ge1$ local linear
images of products of wires on the three sites. A term can use
any pairs and dimensions. Its cost is the sum of the binary
logarithms of its wire dimensions. Write $w$ for the maximum
cost of one term.

If $Z$ realizes the predicate exactly, then
```math
w+\tfrac32\log_2 s\ \ge\ 6mr.
```
To see this, restrict to the selected entries of Section 4, take
the direct sum of the $s$ terms with separate blocks at every site
and add by local maps. ATG additivity before taking the logarithm
costs at most $\tfrac32\log_2 s$, since $3/2$ is the half-perimeter.
The argument is the one used for the preprint's
[lower bound per copy](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L277-L302).

Each single-site flattening has rank $N^{2r}$. The separate rank
tests do not rule out three alternative terms, one for each pair,
each having a single wire of dimension $N^{2r}$ and hence cost
$4mr$. In contrast, the inequality requires **at least
$2^{4mr/3}$ terms** if every cost is at most $4mr$. For $mr\ge2$
even three such terms cannot suffice. The example describes what
those separate tests permit. It does not assert that this lower
bound on the number of terms is attained.

For an arithmetic variant, assume on the **selected entries**
```math
Y^{\otimes r}=Z+G+L,\quad Z\in2^{-p}\mathbb Z,\quad
G\in2^q\mathbb Z,\quad \|L\|_F\le\epsilon\|Y^{\otimes r}\|_F
```
entrywise for the lattices, $p\ge0,q\ge1$ integers. If a network
acts on the full predicate use its coordinate restriction as $Z$.
Put $`\eta=\log_2(1+3\epsilon)+p/(p+q)<1`$. By the
[ATG two-error theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L266)
the following bound survives both errors at once,
```math
w+\tfrac32\log_2 s\ \ge\;
6mr-\frac{12mr\,\eta+\tfrac32\log_2 3}{1-\eta}.
```
Indeed the diameter is one and the selected tensor has $N^{6r}$
entries including zeros. If $p/q$ and $\epsilon$ tend to zero
and $\log s=o(mr)$, then $w\ge6mr-o(mr)$. This applies even
with fixed base and growing strip length, for example binary with
$12r+2$ variable pairs. A relative error estimate on the whole
unrestricted array alone need not imply the hypothesis on the
selected array.

Likewise choose one left and one right word per supported state
at an arbitrary cut from Section 2. The selected matrix is an
identity of size $R=R_m(a,d)$. With the analogous error model on
this matrix and $`0\le\epsilon<1`$, the preprint's
[two-error rank theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L457-L478)
gives the lower bound
```math
\mathrm{rank}\,Z\ \ge\;
(1-\epsilon^2)R\,
\frac{q-\log_2(1+\epsilon/\sqrt{1-\epsilon^2})}{q+p}.
```
These are bounds on specified representations of a table. They do
not imply a lower bound on unrestricted search time, and they do
not turn the two-error comparison into an exact test for an arbitrary
Lychrel candidate.

## 6. Reproduction

~~~sh
python3 -B scripts/verify_atg_strips.py
~~~

The [C++ search](../scripts/atg_strips.cpp) builds the graph from
the [tree rule](../scripts/neutral_tree.hpp), checks every edge
against digit columns, and computes both distance maps by BFS
through $m=10$. It tests each matrix unit through $m=4$ from
every possible starting state, and tests the missing odd return
by Boolean reachability. The [Python verifier](../scripts/verify_atg_strips.py)
uses the coefficients of Section 2 and direct whole-word addition.
Its rank controls enumerate all sum lists up to length 8, 6, 4
for $m=1,2,3$ respectively. It checks the selected identity against
both actual baseline parities through $m=3$, all selected internal
units through $m=2$, and all $4^6$ entries of the binary triangle.
In total the [report](../results/atg_carry_cuts.json) covers
1,398,100 carry states, 69,904 matrix units and 201,339 short sum
lists. The cited ATG theorems themselves are external mathematical
inputs. No numerical verification of a small graph could establish
them.

The [full-table approximation theorem](atg-entropy.md) measures
relative error on all input coordinates. The
[weighted entropy estimate](atg-digit-entropy.md) compares sums
with actual ordered pairs. A different predicate on the
[closed-walk seeds](paired-orbits.md) has its own
[exact ranks](orbit-tensor.md) and [approximation bounds](orbit-entropy.md).
