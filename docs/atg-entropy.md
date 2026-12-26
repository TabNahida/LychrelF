# The cost of approximating the full carry table

**English** · [简体中文](atg-entropy.zh-CN.md) · [Topic index](topics.md)

## 1. Asymptotically sharp cost

Fix $b=2^m$, $m\ge1$. Use the zero-one membership predicate of the
[neutral strip construction](atg-carry-cuts.md#1-what-the-tensor-tests).
Its inputs are $K$ opposite digit pairs, read from outside in. The
argument also covers the alphabet of pair sums, with one copy of
each sum. These two tables have the same exact ranks, but the
multiplicities matter under approximation.

Let $W$ be the adjacency matrix on $4^m$ carry states with entries
counting letters. Thus a sum $q$ contributes weight one for the sum
alphabet and $`b-|b-1-q|`$ for the ordered digit pairs. Write
```math
W R=\lambda R,\qquad L^\top W=\lambda L^\top,\qquad
L^\top R=1,\qquad \pi_i=L_iR_i,\qquad
H=-\sum_i\pi_i\log_2\pi_i .
```
Use positive Perron vectors. Split the strip into $3r+1$ blocks
and assign them successively to $A,B,C,A,\ldots,A$ on the unit
equilateral triangle. Each site gets the joint input of its blocks.
The shortest block length tends to infinity as $r\to\infty$,
**at any rate**. Denote the full table by $Y$.

**Theorem.** Suppose $Z$ is a sum of $s\ge1$ local linear images
of products of pairwise shared indices at the three sites. Let $w$
be the maximum, over its terms, of the sum of the binary logarithms
of the index dimensions. Suppose
```math
Y=Z+G+E,\quad Z\in 2^{-p}\mathbb Z,\quad G\in2^q\mathbb Z,\quad
\frac{\|E\|_F}{\|Y\|_F}=o(1),\qquad p/q=o(1), \qquad\text{(1)}
```
where lattice membership is entrywise and $p\ge0,q\ge1$ are integers.
Then
```math
\boxed{w+\tfrac32\log_2 s\ \ge\ 3rH-o(r).} \qquad\text{(2)}
```
Conversely a **single** product with $w\le3rH+o(r)$ suffices at
vanishing relative error, even with $G=0$ and zero-one $Z$.
The error in (1) is measured on the **entire** array, including
zeros. A hypothesis on carefully chosen test coordinates is
unnecessary.

The exact cost is $6mr$ for sufficiently long blocks by
[the exact triangle theorem](atg-carry-cuts.md#4-a-triangle-inside-actual-digit-strings).
For either alphabet, on then sending $m$ to infinity,
```math
H=m+\frac{(\ln m)^2}{4\ln 2}+O(\ln(m+1)).
```
The [entropy estimate](atg-digit-entropy.md) proves this even
with the nonuniform digit weights. The order of limits matters.
In particular the ratio of the leading approximate and exact
costs tends to one half. No uniform estimate in growing $m,r$
is assumed. These are costs of representing a specified predicate,
without any lower bound on general search time.

Only the last step in the lower bound uses the external
[planar two-error theorem of Arithmetic Tensor Geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L266).
The counting, reductions, entropy estimate and upper bound do
not depend on it.

## 2. Typical cut states and the upper bound

The graph is strongly connected and has a loop at its root $0$.
A word read from a particular source determines its entire path
when defined. Thus $`M=(W^K)_{00}=\|Y\|_F^2`$. To sample an accepted
word uniformly use the Markov chain
```math
P_{ij}=W_{ij}R_j/(\lambda R_i)
```
from the root, choosing uniformly among the letters of a transition,
and condition on a final root. The products telescope, assigning
every accepted word the same probability. The stationary distribution
is $\pi$, and the conditioning event has probability bounded below
as $K$ grows by primitivity.

Each kind of cut, $AB,BC,CA$, occurs $r$ times. The empirical
frequencies of its states tend in probability to $\pi$. In fact
the unconditioned bias in each count is bounded, and its variance
is $O_m(r)$. Both follow by summing the exponential convergence
bound for $P^j$, first over sampling times and then over their
pairwise gaps. All block lengths are positive. Conditioning preserves
the vanishing tail probability. Simultaneously for all types of
cut the errors in frequencies are at most $r^{-1/4}$ with probability
$1-o(1)$.

Give each of the three shared indices all sequences of $r$ cut
states satisfying these frequency bounds. Its dimension is at most
$2^{rH+o(r)}$ by the multinomial bound and the polynomial number
of histograms at fixed $m$. At a site send the incident indices to
the sum of all local words compatible with those endpoints and the
two fixed roots where applicable. Matching across cuts gives at
most one accepting path for each full word, by determinism.
The resulting zero-one tensor differs from $Y$ on $o(M)$ entries,
all accepted. This proves the upper bound.

## 3. Balancing multiplicities locally

For an interior block of length $a\ge2$ call a legal word identifying
if it uses at least one move of lifetime $m$. Such a word fixes
both endpoint states without knowing either in advance, by
[the two-letter argument](atg-carry-cuts.md#3-forcing-every-interior-matrix-unit).
The property is determined by the literal input since a sum reveals
its lifetime. If $B$ deletes those moves from $W$, the number
from $i$ to $j$ is
```math
U_{ij}(a)=(W^a-B^a)_{ij}.
```
The strict Perron comparison gives $`\rho(B)<\lambda`$. Therefore
both $U_{ij}(a)$ and $(W^a)_{ij}$ are
$`(1+o(1))\lambda^a R_iL_j`$ uniformly in $i,j$ and in lengths
at least the shortest block length $a_0$. This estimate alone
cannot be multiplied over all blocks at an arbitrary growth rate
of $a_0$.

Choose an integer $D\to\infty$ so slowly that $D^2=o(\lambda^{a_0})$.
Set $`u_i=\lfloor D R_i\rfloor`$, $`v_i=\lfloor D L_i\rfloor`$.
Eventually all are positive. For each block length take
```math
c_a=\min_{i,j}\left\lfloor\frac{U_{ij}(a)}{u_i v_j}\right\rfloor.
```
From each endpoint class select exactly $`c_a u_i v_j`$ identifying
words. At an end keep only classes using the required root. Call
these selected words regular. Their endpoint labels are unique.
The selected fraction in each class of **all** legal words tends
to one uniformly. The factorization of the selected cardinalities
is exact.

In a uniform accepted input, conditional on its sequence of cut
states, the words in the blocks are uniform in their corresponding
classes. The expected number of irregular blocks is $o(r)$. Markov's
inequality gives a sequence $\delta_r\to0$ such that all but $o(M)$
accepted inputs have at most $\delta_r r$ irregular blocks. We can
therefore allow many irregular blocks. Requiring none would impose
a stronger length condition.

## 4. Extracting a triangle without magnifying the relative error

Use disjoint Cartesian products of local coordinate sets, formed
as follows.

1. Prescribe the positions of all irregular blocks and the literal
   word of each. For each adjacent regular block prescribe its state
   on the side facing an irregular block. Respect the roots at the
   ends. Keep products with $\le\delta_r r$ irregular blocks and a
   nonempty accepting part. Every consecutive string of prescribed
   irregular words has a unique path between its pinned endpoints.
2. The remaining free cuts are precisely the regular-to-regular
   ones. Each of the three kinds has $r_j=r-o(r)$ such cuts.
   Prescribe one histogram of state labels per kind. Impose it on
   each of the two copies at its incident sites, without requiring
   positionwise equality. Use histograms within $o(1)$ in frequency
   of $\pi$, allowing the preceding $r^{-1/4}$ tolerance and the
   effect of deleting up to $2\delta_r r$ positions.

The conditions are local after specifying this data. These products
are disjoint because regularity and regular endpoints are read from
the letters. Together they cover $(1-o(1))M$ accepted inputs.
One has relative Frobenius error at most $`(1+o(1))\|E\|_F/\|Y\|_F`$,
by averaging the squared errors. Allowing independent permutations
of the histogram at the two incident sites is important here.
It retains the entries of value zero.

In this product, each free wire runs over its full type class
(the sequences with exactly the prescribed histogram). Its size
$D_j$ satisfies $`\log_2 D_j=rH+o(r)`$ by Stirling's formula.
At each site every assignment of its incident sequences has the
**same number** of local representatives. Indeed the factors
$c_a$ are fixed, and the products of $u_i$ and $v_i$ are fixed
by the two histograms and pinned endpoints. This holds even for
assignments inconsistent across sites. The value of $Y$ on the
chosen product is exactly the triangle of equality wires with
these uniform repetitions.

Select one local representative uniformly for every local coordinate,
independently across sites. The expected squared relative error of
the resulting unrepeated triangle is the squared relative error
on that product. This follows by summing over all entries, since
each underlying entry has the same repetition factor. Some literal
coordinate restriction therefore has relative error $o(1)$.
It preserves both lattices and never increases the network costs.

The restricted triangle has ATG value $`\sum_j\log_2 D_j=3rH+o(r)`$
and $`D_1^2 D_2^2 D_3^2`$ entries. In the cited theorem the coefficient
$\log_2(1+3\epsilon)+p/(p+q)$ tends to zero, the diameter is one
and the half-perimeter is $3/2$. Thus the supremum of the compatible
functionals on the restricted $Z$ is at least $3rH-o(r)$.
Direct sum followed by local addition gives the upper bound
$w+\tfrac32\log_2 s$ on that same quantity. This proves (2).

All arguments in this section concern the tree-strip predicate.
The [orbit codes](orbit-tensor.md) have useful exact linear
restrictions, but a general change of basis need not preserve
lattices or relative error. The present proof uses only selections
of actual input coordinates.

## 5. Finite checks

~~~sh
python3 -B scripts/verify_atg_entropy.py
~~~

The [native computation](../scripts/atg_entropy.cpp) uses GMP to
test the balancing step in both alphabets through $m=3$. At
length $a$ replace $`u_i,v_j`$ by one plus the integer parts of
$`2^{a/8}(W^a)_{i0}/(W^a)_{00}`$ and $`2^{a/8}(W^a)_{0j}/(W^a)_{00}`$
respectively. Use the exact $c_a$ above. The fractions selected
among all paths, summed over all endpoints, at $m=3$ are

| Alphabet | 32 | 64 | 128 |
| --- | ---: | ---: | ---: |
| Sums | 0.644522 | 0.963402 | 0.999929 |
| Ordered pairs | 0.028950 | 0.649901 | 0.997722 |

The [independent verifier](../scripts/verify_atg_entropy.py)
solves the original digit equations, deletes exactly the moves with
odd deviation from the central sum and powers the two matrices by
repeated squaring. It compares the integer coefficient, total and
selected count in each of the 18 [finite controls](../results/atg_entropy.json).
See also the [separate argument for literal orbit codes](orbit-entropy.md),
where a long block may specify sets of possible endpoints.
