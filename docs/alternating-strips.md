# Alternating overflows in bases five and seven

**English** · [简体中文](alternating-strips.zh-CN.md) · [Topic index](topics.md)

## 1. A restriction at all periods

**★ Tab Ye · LychrelF.** In base **5** or **7**, a return of the form
below cannot have strictly alternating overflows. This holds for
arbitrary positive $m,p,h$, arbitrary fixed digit words $X_i$, and
any nonempty digit words $U_i$. Each numeral is canonical. The
return equation is required for all sufficiently large $k$.

```math
T_b(n)=n+\mathrm{rev}_b(n),\qquad
W(k)=X_0 U_1^k X_1 \cdots U_m^k X_m,\qquad T_b^p W(k)=W(k+h).
```

An overflow adds one digit. Strict alternation means a cyclic
schedule `0101…01` or its rotation. The exclusion holds even if this
schedule occurs only for arbitrarily large parameters, and even if
palindromes are allowed. It leaves the existence of other types of
Lychrel numbers open.

The [earlier result](temporal-center.md#4-a-nonconstant-exterior-in-base-seven)
covered two equally growing blocks in base seven. The new steps are
a six-layer test at the outside in base five and a way of crossing
every possible boundary between growing blocks in both bases.

## 2. The two columns of time

Restrict to one residue class modulo $h$ and absorb extra copies into
the fixed words. We can then take $h=1$. Let $g$ be the total width
of the new blocks in one return. Alternation implies $p=2g$. Work
along an unbounded subsequence with the chosen schedule.

Peel digit pairs from the two ends, starting in every phase at once.
An ordinary step O followed by an overflow H will be called a group.
For this local calculation the time indices can be rotated around
the ring. A cut records the two coefficients for each of the two
steps, in order $(a,d,z,c)$. Use the
[paired equations](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside).
For input sum $q$ and bits $u,v$, the output pairs, read high then
low, and the next cut are

```math
\begin{aligned}
y&=q+ba+u,& x&=(q+d)\bmod b,& s&=x+y,\\
Y&=z+v,& X&=(s+c)\bmod b,& t&=X+Y,\\
(a',d',z',c')&=\left(-u,\lfloor(q+d)/b\rfloor,
      s-bv,\lfloor(s+c)/b\rfloor\right).
\end{aligned}
```

Require legal digits and $-1\le z'<b$. At the root all coefficients
are zero and both high digits must be positive. A group with input $q$ and output $t$
can be followed only by a group with input sum $t$.

**Finite lookahead, unbounded time.** Make a directed edge $q\to t$
for each choice, retaining parallel labels. A closed temporal walk
uses only edges within strongly connected components. For the next
layer extend each retained edge using its new cut. Append the next
input and output sums to its source and target respectively. Trim
again. Every genuine stack of layers projects to a closed walk at
each intermediate stage, so trimming cannot lose a solution.

In base five the following list is exhaustive. An entry `q → i`
means that the first-layer edge has $q=t$, unique digits, and next
cut $i$. Rows 3 and 8 require six layers. All others require one.

| # | $(a,d,z,c)$ | $q\to i$ |
|---:|---|---|
| 0 | $(0,0,0,0)$ | 3 → 1, 4 → 2 |
| 1 | $(-1,0,2,1)$ | 6 → 3 |
| 2 | $(0,0,3,1)$ | ∅ |
| 3 | $(-1,1,3,0)$ | 5 → 4 |
| 4 | $(-1,1,2,0)$ | 6 → 5 |
| 5 | $(-1,1,4,0)$ | 4 → 6, 5 → 7 |
| 6 | $(-1,1,0,0)$ | ∅ |
| 7 | $(0,1,1,0)$ | 2 → 8 |
| 8 | $(0,0,0,1)$ | 3 → 9 |
| 9 | $(0,0,1,1)$ | 2 → 10 |
| 10 | $(0,0,-1,1)$ | 3 → 1, 4 → 2 |

Thus every group has the same first output at a given depth. Start
again one layer deeper. Away from the bounded ends of the strip,
the only surviving radial cycle is `1,3,4,5,7,8,9,10`. In base seven
the analogous cycle has six layers. Here are the streams in order
from the outside inward, up to a common rotation.

| $b$ | $r$ | $y$ | $x$ | $Y$ | $X$ |
|---:|---:|---|---|---|---|
| 5 | 8 | `21202324` | `11213323` | `23242120` | `42410203` |
| 7 | 6 | `230436` | `131535` | `436230` | `461205` |

## 3. Crossing boundaries between growing blocks

For large $k$, the first $k-O(1)$ pairs of $W(k)$ and $W(k+1)$
agree. Section 2 forces the displayed streams through this part,
apart from bounded margins. Each stream has least period $r$.
In particular, a repeated word already covered except for a bounded
margin has length divisible by $r$.

The moving boundaries on either side are at depths $jk+O(1)$, with
positive integer $j$ equal to the sum of the growing widths passed
on that side. Consider them in increasing order for $2j<g$. Suppose
the streams are forced up to a bounded distance before such a boundary.
On a side reaching that boundary the completed widths are multiples
of $r$, hence so is $j$. This also fixes the alignment if the other
side is still inside a longer block.

**Changing the cut.** Choose $j$ overflow groups with no two
consecutive around the circle. In phase $i$ remove $jk-C+f_i$
pairs. Here $f_i$ counts the selected overflows before that phase,
so $f_0=0$ and $f_p=j$. Choose $C$ sufficiently large that all
cuts begin in the forced part. At a selected overflow, remove one
additional output pair. In place of H use the low shift L, with
coefficients $(z-Y,c-X)$. This is just subtraction of the extra
two digits from the equation, as in the
[center calculation](temporal-center.md#4-a-nonconstant-exterior-in-base-seven).
The radial offset on the cycle now advances by one. An unselected
group keeps its offset.

The first and final words again agree in these coordinates up to a
bounded distance before the next boundary or the middle. Indeed, a
block beginning at the current boundary starts at the same relative
position after the shift, including any fixed intervening word. A
block spanning the boundary already follows the stream and the shift
is a whole number of periods. This argument includes the digits just
before the boundary. At intermediate times use the actual digits of
the addition. Hence the local sums close around time throughout the
new interval.

### Finite check at a boundary

Use vertices $(i,e)$ where $i$ is the radial offset modulo $r$ and
$e$ records whether the preceding group used L. Permit H from either
flag to $(i,0)$ and L only from flag zero to $(i+1,1)$.
Give each edge the corresponding ordinary cut and H or L cut.
For L, with current coefficients $(A,D)$, the second output satisfies

```math
A'=s+bA-Y,\qquad bD'=s+D-bX,\qquad
-1\le A'\le0,\qquad 1-b\le D'\le1.
```

Apply the same extension and trimming as before, including the
original vertex in each endpoint. The following are the numbers
of surviving first-layer labels **including the edge of origin**.

| $b$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | $3r$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 66 | 56 | 54 | 54 | 44 | 26 | **24** | 24 |
| 7 | 30 | **18** | | | | | | 18 |

At the last tested depth each of the $3r$ initial edges has exactly
its prescribed continuation. For an edge from offset $i$ to $j'$,
these digits are $(y_i,x_i,Y_{j'},X_{j'})$. The new cut is the
same type with both offsets increased by one. This last check lets
us repeat the argument one layer deeper, leaving a bounded margin.
It prevents even a fixed defect at the boundary. Induction crosses
every boundary strictly before the middle.

## 4. The obstruction at the middle

If the middle lies deep in a growing block, the two streams must
be reverses of one another up to rotation. Neither pair in the table
has this property. The remaining possibility is a boundary at slope
$g/2$. Then both sides have the same growing width, divisible by $r$.
The preceding argument leaves only bounded outer words and a bounded
central gap around two periodic strips. In particular $4r$ divides
$p$. A bounded change of offset or center parity is allowed.

Align the gap by removing an extra pair at every second overflow.
The groups L O H O now follow the prescribed ring at each winding.
The [center certificates](../results/temporal_center.json) exclude
every positive winding and every finite gap. In base five the
invariant has 92 vertices and 268 edges. In base seven it has six of
each. The [inductive check](temporal-center.md#3-an-invariant-covering-arbitrarily-many-periods)
maps all cyclic extensions back into the invariant and excludes a
closed terminal walk. This completes the exclusion.

## 5. Reproduction

The [C++ search](../scripts/alternating_strips.cpp) matches integer
coefficients and computes strongly connected components with Tarjan's
algorithm. The [Python verifier](../scripts/alternating_strips.py)
rebuilds the edges by carries and uses two graph passes. It compares
every projected label and the exact ring used by the center proof.
The [window report](../results/alternating_strips.json) gives all counts.

```sh
xmake build temporal_center
xmake build alternating_strips
python3 -B scripts/verify_temporal_center.py --bin-dir build/native
python3 -B scripts/alternating_strips.py --bin-dir build/native
```
