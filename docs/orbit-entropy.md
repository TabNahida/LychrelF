# Approximation of literal orbit membership

**English** · [简体中文](orbit-entropy.zh-CN.md) · [Topic index](topics.md)

## 1. Results

Use any of the ten [orbit graphs](paired-orbits.md) with the actual
phase-zero digit pairs as letters. Test membership in the closed-walk
language, optionally requiring a shortest representative. Include the
entire input table, including all rejected words. Partition it into
$3r+1$ consecutive blocks, given in order to $A,B,C,A,\ldots,A$ on a
unit equilateral triangle. Let $r$ tend to infinity at fixed graph,
with minimum block length tending to infinity at any rate.

Use the cost $c=w+\tfrac32\log_2 s$ for a sum of $s$ local real linear
images of products of shared pair indices. Here $w$ is the largest sum
of log dimensions in any term. The [exact cost](orbit-tensor.md) is
$3r\log_2 R$ for sufficiently long blocks. We determine the best
leading cost of **relative Frobenius approximation** using only a
finite matrix of the graph. We also give bounds when allowing an
additional arithmetic error. All costs concern this particular table.
They do not lower-bound the time needed to find a Lychrel number.

Use $I,S,U$ as defined in Section 2. They are finite, graph-dependent
entropies, in bits. The following statements apply to both variants
of membership.

* **Real approximation.** If $`\|Y-Z\|_F=o(\|Y\|_F)`$, where $Y$ is
  the table and $Z$ has cost $c$, then $c\ge3rS-o(r)$. A single
  product of cost $3rS+o(r)$ suffices.
* **Two errors.** Suppose $Y=Z+G+E$, where $Z$ is entrywise in
  $2^{-p}\mathbb Z$, $G$ is entrywise in $2^q\mathbb Z$,
  $p\ge0,q\ge1$ are integers, $p/q=o(1)$ and
  $`\|E\|_F=o(\|Y\|_F)`$. Then $c\ge3rI-o(r)$. A zero-one $Z$
  of cost at most $3rU+o(r)$ suffices with $G=0$. If in addition
  $q/r\to\infty$, then $c\ge3rS-o(r)$, with a matching construction
  for a choice of $p=O(r)$. This last upper bound does not prescribe
  $p$ in advance.
* **Two sharp arithmetic cases.** For base nine at strip period five
  and base eleven at strip period six, $I=S=U$. Here the first
  two-error bound already gives the sharp leading cost, even for
  $p=0,q=1$. In general the bounds leave a gap in that regime.

Here are numerical evaluations, without rigorous rounding claims.
The number of complete bipartite components is an exact integer.
The power-of-two row uses the same graph for every exponent $m\ge2$.

| Base | Strip period | $R$ | Complete / all components | $I$ | $S$ | $U$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 42 | 12 / 24 | 3.708874 | 3.951547 | 4.281950 |
| $2^m$ | $2m+2$ | 32 | 14 / 22 | 3.381061 | 3.551553 | 3.897785 |
| 3 | 10 | 50 | 36 / 42 | 4.761337 | 4.821477 | 5.079164 |
| 3 | 20 | 1,020 | 872 / 910 | 4.768153 | 4.828726 | 5.314904 |
| 6 | 4 | 6 | 4 / 5 | 1.857316 | 1.947767 | 2.219308 |
| 6 | 8 | 60 | 28 / 38 | 3.788951 | 3.945989 | 4.460274 |
| 9 | 5 | 378 | 378 / 378 | 5.194509 | 5.194509 | 5.194509 |
| 9 | 10 | 32,006 | 14,814 / 17,986 | 11.577225 | 11.943820 | 12.515274 |
| 11 | 6 | 162 | 162 / 162 | 6.405631 | 6.405631 | 6.405631 |
| 11 | 12 | 38,576 | 37,960 / 38,262 | 4.489893 | 4.490001 | 4.490098 |

The external input is the
[planar two-error theorem of Arithmetic Tensor Geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L266).
We use it only on products of equality wires. For such a triangle
with dimensions $`D_1,D_2,D_3`$ and $`\sum_j\log D_j=O(r)`$, two errors
as above imply
```math
c\ge\sum_j\log_2 D_j-o(r).
```
Indeed the diameter is one, the half-perimeter is $3/2$, the
logarithm of the number of entries is $`2\sum_j\log_2 D_j`$, and
both error coefficients in that theorem tend to zero. Direct sum,
local addition and restriction bound the supremum there by $c$.
For a real approximation without $G$ we can use the same conclusion.
At each fixed $r$ approximate every local map arbitrarily well by
dyadic matrices. This keeps the index dimensions and number of terms.
Use an additional relative error at most $1/r$ and choose $q$ as
large as needed because $G=0$. This argument uses no uniform control
of the norms of the original local maps.

## 2. The finite probability space

Use the [support construction](orbit-tensor.md#2-a-finite-matrix-of-intersections).
For the matrix $M_v$ of a word $v$, every entry is zero or one by
unambiguity. The graph is strongly connected, with a root loop.
There is a word $H$ with $M_H=yx$, where $x$ is a row, $y$ is a
column, $xy=1$ and $x,y$ are stationary under appending or prepending
the root-loop letter. The nonzero rows $xM_v$ form the list $l_i$.
The nonzero columns $M_v y$ form the list $r_j$. Then
```math
B_{ij}=l_i r_j\in\{0,1\}.
```
For example these are ordinary path counts between fixed root
contexts at both ends. The rank of $B$ is $R$.

Let $`W=\sum_a M_a`$ over the individual letters. Use positive
right and left Perron vectors $f,g^\top$ with $g^\top f=1$ and
eigenvalue $`\lambda>1`$. Form the finite automata on the rows
(append one letter) and columns (prepend one letter), omitting
zero transitions and counting distinct letters with multiplicity.
Each automaton is primitive. From a row use a path from any state
in its support to the root and then $H$ to return to $x$. There
is a root loop there and every row is accessible. The column proof
reverses the paths.

The right Perron coordinates of these two automata are respectively
$l_i f$ and $g^\top r_j$, with the same eigenvalue $\lambda$.
Normalize their left Perron coordinates $`a_i,b_j`$ by
```math
\sum_i a_i l_i=g^\top,\qquad \sum_j b_j r_j=f .
```
The identities follow up to scale by summing the transition equations.
In particular the following probabilities sum to one,
```math
P_{ij}=a_i b_j B_{ij}.
```

* $I$ is the mutual information of the two endpoints under $P$.
* $S$ is the entropy of the squares of the singular values of
  the matrix $Q$ with entries $\sqrt{P_{ij}}$. Its squared Frobenius
  norm is one. In particular $S\le\log_2 R$.
* $U$ is the entropy of the rectangle label in the following
  partition of the ones of $B$. In each connected component of
  the bipartite graph try grouping equal rows, grouping equal
  columns, and grouping by the unique common graph state. Each
  grouping partitions the ones into disjoint rectangles. In the
  third grouping the rectangle for a state is the product of the
  two sets of supports containing it. Choose the least conditional
  entropy of these three partitions in each component, retaining
  the component as part of the label.

If each component is complete bipartite, the conditional endpoint
distribution there factors, the corresponding matrix block has
rank one, and one rectangle per component suffices. All three
quantities are then the entropy of the component. For illustration,
the base-six period-four case has four isolated edges and one
three-edge component with two vertices on each side. It fails
this criterion by one missing edge.

## 3. Counting long blocks

Let a good word contain $H$ and have a nonzero matrix. Its matrix
is $`r_j l_i`$ for uniquely determined supports. For an interior
block of length $n$ the number of good words of this kind satisfies
```math
N_{ji}(n)=(1+o(1))\lambda^n b_j a_i. \qquad\text{(1)}
```
The error tends to zero uniformly over the finite lists as the
minimum length grows.

Here are details of the independence at the two ends of a block.
The number of paths of length $k$ avoiding $H$ is $o(\lambda^k)$.
Indeed, from each state there is a path of bounded length to
the root and then the specified word from root to root. In the
Markov chain assigning an arc from $u$ to $v$ probability
$`f_v/(\lambda f_u)`$ this has uniformly positive probability in
a bounded window. The avoidance probability decays geometrically.
Telescoping relates path counts to this probability with bounded
endpoint factors.

Write $k=\lfloor n/3\rfloor$. For good prefixes of length $k$
with $`M_v=r_j l_t`$, the sum of $l_t f$ is
$(1+o(1))\lambda^k b_j$. To see this, substitute $`f=\sum_h b_h r_h`$.
For each $h$ the nonzero contributions count precisely the good
words sending $r_h$ to $r_j$ under prepending. Dropping the good
condition costs $o(\lambda^k)$. The column automaton counts all
such words by a matrix power, with leading term
$`\lambda^k(g^\top r_h)b_j`$. Sum with the factors $b_h$.
Likewise the sum of $g^\top r_s$ over good suffixes with
$`M_v=r_s l_i`$ is $(1+o(1))\lambda^k a_i$.
For a fixed prefix and suffix the number of suitable middle words
is $`l_t W^{n-2k}r_s`$, by unambiguity. Its leading term factors
as $`\lambda^{n-2k}(l_t f)(g^\top r_s)`$. Pairs having a literal
path but missing an occurrence of $H$ in either third contribute
$o(\lambda^n)$. This proves (1).

At the left end fix source root $e$, and keep only the row label $i$.
The count is asymptotic to $\lambda^n(e^\top f)a_i$. At the right
end the count with column label $j$ is asymptotic to
$\lambda^n b_j(g^\top e)$. This follows by summing (1) over
compatible endpoints. For shortest representatives exclude the
first $h$ root loops, as in the [exact proof](orbit-tensor.md).
Require an occurrence of $H$ after the first $h$ letters of the
first block. This loses a negligible fraction. A contribution
starting with the excluded path is exactly the row of its
length-$`h`$ deletion, which has the same final row label.
Subtracting those words multiplies the left count asymptotically
by $`1-\lambda^{-h}>0`$. Unambiguity precludes a second path to
any of those same endpoints.

## 4. Exact regular subsets

We need factored integer counts even when the shortest block grows
much more slowly than $\log r$. Use the [balancing argument](atg-entropy.md#3-balancing-multiplicities-locally).
Choose $D\to\infty$ with $D^2=o(\lambda^{n_{\min}})$, and put
$`u_j=\lfloor D b_j\rfloor`$, $`v_i=\lfloor D a_i\rfloor`$.
For each interior length choose
```math
d_n=\min_{j,i}\left\lfloor\frac{N_{ji}(n)}{u_j v_i}\right\rfloor.
```
Select exactly $`d_n u_j v_i`$ words per class. At the first and
last blocks use the same recipe with only the factor $v_i$ or $u_j$
respectively. For large lengths every class is nonempty, and the
selected fraction tends uniformly to one. Call the selected words
regular. Inside each class their literal coordinates can be indexed
by the separate copies of the endpoint labels and an independent
index of size $d_n$.

Under the uniform measure on accepted words, all but $o(1)$ of the
mass has $o(r)$ irregular blocks. Indeed at any one position the
discarded paths with no anchor have negligible fraction by the
avoidance bound, uniformly in the lengths of the surrounding
segments. Each good class has identical matrices or identical end
vectors, so discarding a vanishing fraction there discards that
same fraction of its completions. Equivalently, a specified path
of length $n$ has at most $O(\lambda^{K-n})$ completions for total
length $K$, and there are $\Theta(\lambda^K)$ accepted words.
Use expectation and Markov's inequality to choose a common cutoff
$\delta_r r$ with $\delta_r\to0$ for the number of irregular blocks.

Partition by irregular positions and by the **coarse** regular
support on every side facing an irregular block. For a lower bound
also fix every irregular literal word. These restrictions give
disjoint products of local coordinate sets. Keep nonempty accepting
parts. An intervening string of fixed irregular words contracts to
one between its prescribed supports or boundary roots. This follows
by a nonzero completion and unambiguity. Every free cut, between
two regular blocks, now has the matrix $B_D$ obtained by making
$v_i$ copies of row $i$ and $u_j$ copies of column $j$ in $B$.
All other indices are local repetition factors. Thus each product
contains a tensor product of $`n_1,n_2,n_3`$ copies of this matrix,
one collection per orientation, with $n_j=r-o(r)$.

These products together contain $1-o(1)$ of the squared Frobenius
norm of the target. Select one where the relative error is $o(1)$,
by averaging squared errors including the zero entries. Local
repetition factors can be removed by uniformly selecting one
representative at each local coordinate and averaging again.
The result has the same lattice conditions when present.

For an upper bound, retain the same partition **without** prescribing
irregular literal words. There are $2^{o(r)}$ cases, by the binomial
bound on the positions and the constant number of supports per
pinned side. The irregular portions can be represented exactly with
the original graph states at the $o(r)$ affected cuts. The boundary
support vectors are fixed, so this part factors from the free wires.
Every nonzero contraction of an irregular portion is one, by extending
to the root at both ends. A possible shortest-representative rule
belongs entirely to the first block. It can be implemented there
by subtracting the excluded paths. All cases have disjoint coordinate
support, so uniform relative error estimates on the free wires suffice.
The sum can be folded into a single product by adjoining the case
index to each of the three shared indices and requiring agreement at
each site. This costs $o(r)$ additional bits.

## 5. A coordinate lower bound from mutual information

Write $T$ for the number of ones in $B_D$. Under a uniformly
chosen one, the coarse joint law is $`P^{(D)}_{ij}=v_i u_j B_{ij}/T`$,
which converges to $P$. Conditional on the coarse pair the copy
indices are uniform and independent. The mutual information $I_D$
of the expanded endpoints is therefore that of $P^{(D)}$, tending
to $I$.

Here is a way to obtain an approximate equality wire without
linear changes of basis. For a compatible expanded pair let $d_L$
and $d_R$ be its row and column degrees. Put
$`\mu_L=\mathbb E\log_2 d_L,\ \mu_R=\mathbb E\log_2 d_R`$. Then
```math
I_D=\log_2 T-\mu_L-\mu_R .
```
For one orientation take $n=r-o(r)$ copies. Call a sequence of
compatible pairs typical when the two sums of log degrees are at
most $n(\mu_L+\eta)$ and $n(\mu_R+\eta)$ respectively, with
$\eta=n^{-1/4}$. Its probability is $1-o(1)$ by Chebyshev's
inequality. The log degrees after subtracting $\log_2 D$ are
uniformly bounded by positivity and finiteness of the supports.

For $`I>0`$ sample independently, **with replacement**, a uniform
typical pair of endpoint sequences for each of
$N=\lfloor 2^{n(I_D-3\eta)}\rfloor$ wire labels. For $I=0$ take
one such pair. Map each endpoint label to its selected literal
coordinates. These maps can repeat coordinates. For matching labels
the target is one and the probability of any given coordinate pair
is at most $(1+o(1))/T^n$. For different labels the choices are
independent. At most $2^{n(\mu_L+\eta)}$ compatible typical pairs
use any one row sequence, and similarly for columns. Thus the
probability of any given pair, **even an incompatible one**, is
at most
```math
(1+o(1))\,T^{-n}\,2^{-n(I_D-2\eta)} .
```
For $I=0$ there are no mismatched choices.

Use independent selections in the three orientations. For one
orientation, summing the probability bounds over all label pairs
gives at most $(1+o(1))N/T^n$ at any entry, with the contribution
of different labels $o(N/T^n)$. Multiply the three bounds. The
expected squared error of the restricted $E$, divided by the number
of ones in the equality triangle, is $o(1)$. Apply the same sum
to the original target on label triples having at least one mismatch.
The expected fraction of extra ones relative to the equality
triangle is $o(1)$ as well. This latter term is needed because an
off-diagonal entry can be compatible. Choose a sample making the
sum of both normalized quantities $o(1)$, and absorb the extra ones
in the norm error. All maps used are coordinate selections, preserving
both lattices. The external theorem gives $c\ge 3rI-o(r)$.

For the upper bound lift each rectangle to all its endpoint copies.
A compatible sequence has a unique rectangle string, with independent
letters of a distribution tending to the one in Section 2. Restrict
each orientation to typical strings. For example retain frequencies
within $n^{-1/4}$ of their current expectations. This retains
$1-o(1)$ of the ones and uses at most $2^{nU+o(r)}$ shared labels.
The endpoint maps test membership in their own sides of the named
rectangles. Their contraction is zero or one throughout. Section 4
then gives the asserted integer construction.

## 6. A sharp cost via singular values

For the real lower bound one can simply remove the uniform repetitions
isometrically. For the arithmetic version we detail the size of every
map so that the precision loss is accounted for.

On each free wire replace the expanded coordinates by coarse labels.
For each local assignment of coarse endpoint strings sample uniformly
one of its copy assignments, independently at different sites.
Multiply its coordinate by the product, over its endpoints, of
$\sqrt{v_i}/T^{1/4}$ on a row and $\sqrt{u_j}/T^{1/4}$ on a column.
For a fixed coarse entry, the product of squared factors is the
number of its copies divided by the total number of ones. The
expected squared error is therefore the original **relative squared
error**, including at zeros. Choose a sample with error $o(1)$.
The target becomes the unit-norm product of matrices
```math
Q_D(i,j)=\sqrt{v_i u_j/T}\,B_{ij}\ \longrightarrow\ Q(i,j).
```
The scalar endpoint factors and their reciprocals are bounded.
For the arithmetic argument we retain this chosen coordinate
selection and defer all nonintegral maps to the end.

Use orthogonal singular-vector bases on the two ends of each
wire. The diagonal entries are nonnegative. Their squares have
entropy $S_D\to S$, since the dimensions are fixed. The rank stays
$R$ by invertible diagonal scaling, so all positive singular values
are bounded below uniformly for large $D$. For each orientation the
squared singular entries are product probabilities on strings.
As in Section 5 the typical strings have total mass $1-o(1)$ and
number at most $2^{nS+o(r)}$. Keeping just these entries gives the
upper bound for real approximation. Inverting the endpoint factors
and repeating the coarse entries restores exactly the original
relative squared error on expanded inputs.

For a lower bound partition typical strings further by their exact
histograms, independently in each orientation. For any one such
histogram use its full class at **both** ends without imposing
positionwise agreement. These coordinate products are disjoint.
They capture $1-o(1)$ of the target mass, so one product has
relative error $o(1)$. Its target is a positive constant times the
equality triangle, with dimensions $2^{n_j S+o(r)}$ by the
multinomial formula. Divide by the constant and apply the triangle
bound. This proves the real lower bound.

For the lattice lower bound with $q/r\to\infty$, compose the
nonintegral maps **after** all coordinate selections of copies.
At each site the remaining input and output dimensions are at most
$2^{O(r)}$. Each map has norm at most $2^{O(r)}$, including the
reciprocal of the positive diagonal constant. The unscaled selected
target is zero-one with norm at most $2^{O(r)}$. The selected norm
error also has norm at most $2^{O(r)}$ before weighting, since the
weight inverses have that bound. Round each of the three local maps
to multiples of $2^{-Cr}$ for a sufficiently large fixed integer
$C$. The perturbation in operator norm per map is at most
$2^{-Cr+O(r)}$ by the entry count. Expanding the product of the
three maps shows that the rounded target differs from its intended
triangle by $o(1)$ in absolute norm. The same perturbation estimate
holds on the norm error. No norm bound on $Z$ or $G$ is needed,
since the rounded maps are applied identically to the entire
equation. The two new lattice parameters may be taken as
$p+3Cr,q-3Cr$. Their ratio still tends to zero, and the latter
is eventually positive. The external theorem gives $c\ge3rS-o(r)$.

Finally the singular-value upper construction can also be made
dyadic. Before expanding copies, the local factor matrices
implementing the truncated singular expansion and inverse weights
have $2^{O(r)}$ entries bounded by $2^{O(r)}$. Rounding these at
precision $Cr$ changes each coarse entry by at most $2^{-Cr+O(r)}$.
The number of coarse entries and the largest ratio of a copy
multiplicity to the number of ones are both at most $2^{O(r)}$.
Thus the restored relative error changes by $o(1)$ for large
enough $C$. The repetition, pinning and irregular-block operations
use integers and do not increase the denominator. This gives
$p\le3Cr$ with $G=0$.

## 7. Reproduction

~~~sh
python3 -B scripts/verify_orbit_tensor.py
python3 -B scripts/verify_orbit_entropy.py
~~~

The [C++ computation](../scripts/orbit_entropy.cpp) forms both
automata and computes Perron weights. It splits the weighted
incidence matrix into connected components and diagonalizes the
smaller normalized Gram matrix of each by cyclic Jacobi rotations.
The [Python check](../scripts/verify_orbit_entropy.py) binds the
lists to the [exact rank certificates](../results/orbit_tensor.json),
recomputes the sparse eigenvector equations against the growth
brackets, checks each graph component and tests every spectral
value using a separate Householder reduction and Sturm counts.
It evaluates all three entropies and the component entropy.
The [reported numerical values](../results/orbit_entropy.json)
are rounded diagnostics. In particular the exact equalities in
the two rectangular cases follow from the edge counts in each
component, independently of the floating-point calculations.
