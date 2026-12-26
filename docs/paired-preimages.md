# Counting ordinary Lychrel integers by several inverse steps

**English** · [简体中文](paired-preimages.zh-CN.md) · [Topic index](topics.md)

Let $L_b(D)$ count the canonical **exactly** $D$-digit positive
integers in base $b$ that avoid palindromes under reverse-and-add,
including time zero. Write $T_b$ for that map.

**Theorem, with finite integer certificates.** For every row below,
$`L_b(D)=\Omega_b(\lambda^{D/2})`$. This holds at all sufficiently
large lengths of either parity. Equivalently the same construction
supplies at least order $X^{\log_b(\lambda)/2}$ such integers up
to $X$, by using the largest fully included length. For example
the exponents are greater than 0.8476 in base three, 0.8039 in base
five and 0.7336 in base six. The counts allow trajectories to merge. The
[orbit codes](ternary-lychrel.md#3-arbitrary-codes-and-distinct-forward-trajectories)
address the separate requirement of never merging.

| Base | $\lambda$ | Phase | Steps $m$ | Fixed lengths | Vertices | Edges |
| ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 2 | 3.56 | 0 | 16 | 9, 10 | 948,254 | 2,055,022 |
| 3 | 6.44 | 4 | 13 | 88, 89 | 1,339,753 | 4,092,480 |
| 4 | 9.09 | 2 | 12 | 8, 9 | 581,074 | 1,775,308 |
| 5 | 13.30 | 18 | 13 | 1,629 and 1,716 | 1,301,425 | 4,417,466 |
| 6 | 13.86 | 1 | 12 | 110, 111 | 2,940,452 | 9,531,380 |
| 8 | 23.10 | 3 | 12 | 8, 9 | 1,215,422 | 4,452,528 |
| 9 | 27.37 | 2 | 11 | 104, 99 | 944,283 | 4,973,414 |
| 11 | 26.48 | 0 | 8 | 56, 57 | 20,766 | 83,893 |
| 16 | 54.23 | 4 | 10 | 8, 9 | 110,032 | 434,274 |

The fixed lengths are those before the variable strip is inserted.
The factors in the table are rational lower bounds, not estimates of
the total counting function. A [uniform theorem for powers of
two](power-of-two-preimages.md) analyzes the window with no overflow.

## 1. A window ending in complementary sums

In binary start with $H_2$ and $Q_{2,1}$ in the [power-of-two family](power-of-two-family.md). Insert the variable pairs just inside the first and last two digits. With $k$ neutral pairs these words become $H_{k+2}$ and $Q_{k+2,1}$. Use [quinary lines 1 and 2](quinary.md) for base five. For the remaining bases take the two starting parities in the [paired period table](paired-periods.md).

In all nine bases the same exponents still hold when counting only [starts with no predecessor](root-images.md). For example, the binary exponent exceeds 0.9159. Extend the following growth and carry strings periodically and use the zero-based starting phase in the first table.

| Base | Overflow $\delta$ | Carry $c$ |
| ---: | --- | --- |
| 2 | 10 | 10 |
| 3 | 00111 | 11010 |
| 4 | 001 | 001 |
| 5 | 0010010101100100010111 | 0110010101011100010101 |
| 6 | 01 | 10 |
| 8 | 0001 | 0001 |
| 9 | 00011 | 00001 |
| 11 | 001 | 011 |
| 16 | 00001 | 00001 |

Put $n=b-1$. A baseline at each time has fixed ends $X,Y$ of
equal width and a fixed core $M$ between two runs of length $k$.
The runs have digits $a,n-a$ with $a=0$ or $n$. When passing a
period boundary, absorb all new pairs into $M$, keeping $k$ fixed.
The core and ends can change with time. In all cases
$`X\ne Y^*`$, where star is reversal. They exclude a palindrome even
if every pair of the variable strip is changed. The
[baseline certificates](../results/paired_periods.json) and the
[quinary data](../results/quinary.json) determine all phases. Only their positive arithmetic identities are needed.

During each of $m$ steps allow all $k$ pairs in the strip to change.
Require the same ends and cores as the baseline at every time.
Keep its boundary cuts at **both** edges of the strip. For
$`S(M)=[M]+[M^*]`$ the inner boundary satisfies
```math
S(M)+\alpha b^{|M|}+\beta=[N],\qquad
(\alpha,\beta)=(b^\delta c-1,c),\qquad |N|=|M|+\delta.
```
Here $N$ is the next fixed core. These identities are checked
directly. The same cut also works outside a baseline strip of
any length, since it has the loop of sum $n$ with output digits
$nc,n(1-c)$. The unchanged ends therefore suffice.

At time $m$ require that every strip pair have sum $n$, without
specifying its split. Then one more addition gives exactly the
ordinary baseline for that time. All earlier words have the fixed
mismatch, and the baseline is already proved to avoid palindromes
forever. This proves the desired conclusion for every seed fitting
the window.

For example the four shortest nonempty quinary strips give 5, 29, 185 and
1,241 starts, respectively, in **each** parity. After 13 additions all inserted
pairs have sum four. One more addition merges them into the baseline.
The inequality $13.3^5>5^8$ puts the exponent strictly above $4/5$.

## 2. Counting without duplication

A vertex lists the $m$ cut entries $`(\alpha_i,\beta_i)`$ in temporal
order. Every $\beta_i$ is a bit, and $`-1\le\alpha_i<b^{\delta_i}`$.
The root contains the prescribed boundary entries. An edge inwards
to $`(A_i,B_i)`$ starts with a label $q_0$ between zero and $2n$.
Test, for $`0\le i<m`$,
```math
x_i=q_i+\beta_i-bB_i,\qquad
y_i=(q_i+b\alpha_i-A_i)/b^{\delta_i},\qquad
q_{i+1}=x_i+y_i.
```
Both $`x_i,y_i`$ must be integer digits. Require $q_m=n$. These are
the [cut identities](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside).
They extend a valid equation at a deeper cut by a digit pair on
both words, with next high and low digits $`y_i,x_i`$. Thus each
closed root walk gives genuine ordinary additions by expanding
from the core outwards and reattaching the ends. At the initial
time allow each ordered digit split of $q_0$. Give the edge weight
$`b-|n-q_0|`$ for precisely these choices.

There is no multiplicity from guesses of carries. For fixed initial
sums and splits the numerical words at every subsequent step are
unique by ordinary addition and canonical notation. Their digits
determine all the deeper entries from the root by the displayed
equations, one depth at a time. Even the first image only needs
the sums. Distinct paths with the same initial sums would therefore
coincide in every vertex and label. Equal ordered splits on the
same path give the identical seed. For the weighted adjacency
matrix $A$ the exact number constructed at length $D_0+2k$ is
$(A^k)_{00}$, where $D_0$ is the fixed length from the table.

A useful way to find this graph starts with a vertex and a single
loop of label $n$. Prepend the last time step by taking the product
with the one-step transition rule. Retain an edge only when its
output sum is the old edge's input label. Its new label is its
input sum. Trim to vertices reachable from and returning to the
new root. Repeat in reverse temporal order. Every closed walk
projects to a closed walk at each earlier construction stage, so
trimming preserves all closed walks.

## 3. Small hand checks

The following two windows use $m=2$. They require no large search.
In base three take phase zero, $\delta=00,c=11$. Write a vertex
as the sequence of $(\alpha,\beta)$ entries. In the order
```math
((0,1),(0,1)),\quad ((-1,0),(0,1)),\quad
((0,1),(-1,0)),\quad ((-1,0),(-1,0))
```
the matrix is
```math
A=\begin{pmatrix}
3&1&0&0\\1&3&2&0\\0&2&3&1\\0&0&1&3
\end{pmatrix}.
```
It has a positive eigenvector $(1,1+\sqrt2,1+\sqrt2,1)$
with eigenvalue $4+\sqrt2$. The first four root counts are
$3,10,36,140$.

In base six take phase one of A, $\delta=10,c=01$. Use the order
```math
((-1,0),(0,1)),\quad ((2,0),(-1,1)),\quad
((5,1),(-1,0)),\quad ((2,1),(0,0)).
```
The corresponding matrix is
```math
A=\begin{pmatrix}
6&0&0&3\\6&0&0&0\\0&3&6&0\\0&0&6&0
\end{pmatrix}.
```
Its positive eigenvector $(1,\sqrt3-1,1,\sqrt3-1)$ gives
$\lambda=3+3\sqrt3$. The first four counts are $6,36,216,1620$.
The exact cut lists and input labels for both examples are checked
by the tests. The same weighted-walk argument applies to either
case.

## 4. Rigorous growth and reproducibility

It suffices to exhibit a strongly connected graph with a root loop
and a nonzero integer vector $w\ge0$ satisfying
```math
1000Aw\ \ge\ t w,\qquad t=1000\lambda.
```
Indeed, reach a positive coordinate from the root in a fixed number
of steps. By iteration of the inequality, the total weight of paths
from there of length $j$ is at least a positive constant times
$\lambda^j$. Close every path back to the root in a common bounded
number of further steps by padding with the loop. All weights are
positive integers and distinct prefixes remain distinct. This proves
the bound for every sufficiently large $k$. The two baseline lengths
give both parities. For a positive real eigenvector the same argument
works without rational rounding.

The [C++ program](../scripts/paired_preimages.cpp) constructs the
graph by ordinary carry propagation, then decodes each vertex,
checks distinct vertex labels and edges, verifies every edge anew by
the displayed cut equations and checks both directions of connectivity.
Even an incomplete graph passing these checks suffices. Integer
power iteration rescales by shifts to propose $w$. The largest row
sum bounds every multiplication, and the inequality is checked
again in 128-bit integers by scattering on the transposed edges,
using the interval of allowed high digits for the split counts.

The [Python verifier](../scripts/verify_paired_preimages.py) checks
both parities, the polynomial identities, the boundary equations and
the short counts by literal reverse-and-add for every sum list through
three pairs, or four for bases up to six. No floating-point spectral
estimate enters any decision. Recreate and compare the
[report](../results/paired_preimages.json) with

~~~sh
python3 -B scripts/verify_paired_preimages.py
~~~

The finite windows are choices for lower bounds. This method neither
bounds the time to enter a family from an arbitrary seed nor counts
all possible ancestors.
