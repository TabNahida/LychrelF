# Exact arithmetic tensor geometry for the literal orbit codes

**English** · [简体中文](orbit-tensor.zh-CN.md) · [Topic index](topics.md)

## 1. The predicate and its dimensions

Use any one graph from [closed-walk orbits](paired-orbits.md).
Read only the actual **initial** inserted digit pairs from the
outside in. A letter is a high and a low digit. No carry, future
digit, path index or hidden time coordinate is an input. Give the
word value one if a walk reads it from root to root, zero otherwise.
One may also require the shortest representative of each forward
orbit in that row. Every accepted input, when placed in the specified
shell around the fixed core, gives an ordinary Lychrel number.

The cut between an outer block of $a$ pairs and an inner block
of $d$ pairs gives a matrix. The following are its **exact ranks
over every field** once $a,d$ meet the displayed sufficient lengths.
Use $a'$ in place of $a$ for shortest representatives. The column
$w$ is an interior length for the tensor theorem below.

| Base | Strip period | Graph size | Rank $R$ | $a$ | $a'$ | $d$ | $w$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 46 | 42 | 13 | 20 | 13 | 23 |
| $2^m$, $m\ge2$ | $2m+2$ | 36 | 32 | 12 | 19 | 12 | 22 |
| 3 | 10 | 58 | 50 | 23 | 45 | 23 | 44 |
| 3 | 20 | 1,190 | 1,020 | 80 | 102 | 80 | 154 |
| 6 | 4 | 6 | 6 | 4 | 7 | 4 | 7 |
| 6 | 8 | 60 | 60 | 15 | 18 | 15 | 28 |
| 9 | 5 | 424 | 378 | 59 | 67 | 59 | 116 |
| 9 | 10 | 47,282 | 32,006 | 63 | 71 | 62 | 122 |
| 11 | 6 | 172 | 162 | 34 | 64 | 33 | 66 |
| 11 | 12 | 41,144 | 38,576 | 315 | 379 | 314 | 659 |

**Tensor theorem.** Partition the input into consecutive blocks,
one per visit of a walk on a finite set of sites. Give the blocks
at a site jointly to that site. Assume the first and last blocks
meet the end lengths and all internal blocks have length at least
$w$. The predicate and the product of shared indices of dimension
$R$ across the successive cuts transform to each other by local
linear maps. The two transformations can be taken over the integers.

Consequently every compatible planar spectral functional of
[Arithmetic Tensor Geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L234-L266)
normalized on binary wires has the same value
```math
(\log_2 R)\sum_j |s_j-s_{j+1}|,
```
where $s_j$ is the site of block $j$. For $A,B,C,A,\ldots,A$
making $r$ circuits around the unit equilateral triangle this is
$3r\log_2 R$. Thus the power-of-two construction for every $b\ge4$
in the table has value **$15r$**. A sum of $s$ local images of
pair-wire products of individual cost at most $c$ at this triangle
must have $`c+\tfrac32\log_2 s\ge3r\log_2 R`$, by direct sum and
restriction as in [the carry-strip application](atg-carry-cuts.md#5-what-single-cuts-miss).
The rank and the two linear maps are elementary. The geometric
evaluation uses the cited external theorem.

## 2. A finite matrix of intersections

Write $e$ for the root column and $M_v$ for the transition matrix
reading a literal word $v$, with sources indexing rows. Each entry
is zero or one. If there were two different walks with the same
endpoints and input, prepend and append fixed paths from and to
the root. This contradicts [path uniqueness](paired-orbits.md#3-exact-removal-of-duplications).
The unrestricted predicate is $e^\top M_v e$. For the restricted
one omit paths whose first $h$ arcs are all root loops, where $h$
is the number of new pairs per core period.

Let $z$ now denote the **letter** of the root loop. It may also
occur on other arcs. Find $t\ge1$ such that $`Z=M_{z^t}=M_{z^{t+1}}`$.
Set $l=e^\top Z$ and $r=Ze$. The two finite sets
```math
\mathcal L=\{l M_v\ne0\},\qquad
\mathcal R=\{M_v r\ne0\}
```
are taken over all words, including the empty one. Their elements
are indicator vectors. The notation denotes the nonzero vectors,
identified by their supports. In both searches start at the indicated
vector, advance by single letters and retain all nonzero results.
The reverse search prepends letters. The maximum shortest distances
in the two searches are $`d_L,d_R`$.

Form $`B_{ij}=l_i r_j`$ for $l_i\in\mathcal L$, $r_j\in\mathcal R$.
This is exactly the size of the intersection of the two supports
and is at most one. After a short transient (at most two letters
in the table), every nonzero row $e^\top M_v$ belongs to
$\mathcal L$. The corresponding column statement holds at the
other end. To prove this, start at $e$ on the appropriate side,
discard vectors in the respective closed sets, and check that no
vectors remain after the stated number of steps. Conversely each
$l_i$ occurs at every length at least $t+d_L$ by padding its
shortest witness on the outside with $z$'s. Each $r_j$ occurs at
every length at least $t+d_R$.

Therefore the long cut matrix consists of entries of $B$ with
possible repeated or zero rows and columns, and contains $B$.
Elimination uses only pivots $1,-1$ and ends in the zero matrix.
In particular it exhibits a square submatrix $`B_*`$ of size $R$
and determinant $\pm1$. These two facts prove the rank in every
characteristic. For instance the larger base-nine graph gives
41,736 left and 37,306 right vectors. There are 80,194 nonzero
pairings and 32,006 pivots.

## 3. A word with a rank-one transition

The data also provide a word $H$ such that $M_H=r l$. Its length
can be increased arbitrarily. Usually $H=z^t$ works. At base
eleven with strip period twelve, the stationary power has other
components. Insert the labels of a 30-pair root excursion between
two copies of $z^4$. The resulting 38-letter word has the required
outer product. Extra $z$'s can be added at either end. The certificate
checks these matrix identities on **all** states.

For a cut with the shortest-representative requirement, any long
prefix row is an unrestricted row less the contribution of paths
starting with $h$ root loops. That contribution is zero or the row
of its length-$`h`$ deletion. Both are in the span of $\mathcal L$
once the prefix length is at least $h$ plus the left transient.
To recover all rows, start with the labels of a nonempty first
return $E$ leaving the root by a nonloop arc. Follow them by $H$
and a shortest witness for $l_i$. Since $e^\top M_E r=1$ by
unambiguity and the root contribution, this produces exactly $l_i$.
All continuations through $H$ involved here can use that excursion.
No path with the excluded prefix can contribute. Additional padding
goes inside $H$. Taking the larger of the two length requirements
gives the displayed $a'$.

Now choose any selected column $`r_j=M_v r`$ and selected row
$`l_i=l M_u`$. The interior word $v H u$ has matrix $`r_j l_i`$.
It can have any prescribed length at least
$`w=d_R+|H|+d_L`$. Select these coordinates independently in each
interior block, and the corresponding rows and columns in the
end blocks. The restricted table is a product of copies of $`B_*`$
along the cuts. Each copy becomes an identity wire by applying
the integer inverse on one leg. Sites receiving several blocks
perform the tensor product of the corresponding maps.

For the reverse transformation one can factor successively across
the ordered cuts. At each cut choose the indicated $R$ prefix
witnesses and $R$ suffix witnesses. Their intersection is $`B_*`$.
Any prefix row is a linear combination of these prefix rows, with
integer coefficients given by evaluating at the selected suffixes
and multiplying by $`B_*^{-1}`$. Extending a prefix by a block preserves
each such linear relation on the remaining suffixes. This gives an
integer transition matrix per block word, with a row and column
at the ends, and a dimension-$`R`$ contraction at each cut. Group
these local maps by site. This proves both transformations.

## 4. Verification

~~~sh
python3 -B scripts/verify_paired_orbits.py
python3 -B scripts/verify_orbit_tensor.py
~~~

The [C++ calculation](../scripts/orbit_tensor.cpp) constructs the
stationary power, the excursion, both support collections and the
sparse pivot lists. The [Python verifier](../scripts/verify_orbit_tensor.py)
binds the original graphs by digest, rederives the literal labels,
checks the stationary power and rank-one word, proves reachability
and closure, checks entry after the transient, and replays every
integer row operation. The [report](../results/orbit_tensor.json)
includes the digest of each proof stream. In the uniform graph
the phase-zero digits $0,1,2,3$ lift to $0,1,b-2,b-1$.
The [affine argument](paired-orbits.md#4-one-graph-for-every-power-of-two)
shows that checking the two values $b=4,8$ fixes the formula.
This preserves every label equality for $m\ge2$.

These are statements about specific sets of ordinary Lychrel seeds
and specific representations of their membership predicates.
Neither applies to general search time. The rank-one reductions
here can use linear changes of basis. A full-array error theorem
requires additional control, as in [the tree case](atg-entropy.md).

The [separate approximation theorem](orbit-entropy.md) uses the
nonzero supports and the same anchor words. It controls the effect
of overlapping supports on full-table error without assuming that
the integer changes of basis here preserve norms.
