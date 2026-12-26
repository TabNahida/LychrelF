# More disjoint forward orbits by inserting closed walks

**English** · [简体中文](paired-orbits.zh-CN.md) · [Topic index](topics.md)

## 1. The result

Let $T_b$ be ordinary reverse-and-add. Two seeds represent the same
orbit here if $`T_b^i x=T_b^j y`$ for some $i,j\ge0$, possibly different.
All seeds below avoid palindromes from step zero onwards. For each
row there is an explicit collection of **pairwise nonintersecting
forward trajectories**. Its representatives of length $D+2k$ number
$\Theta(\rho^k)$ as $k\to\infty$. The constants are for a fixed row.

$P$ is the period of a fixed center, $L$ the independently chosen
time period of the inserted block, and $h$ the number of padding
pairs gained per $P$ steps. The last entry is a lower endpoint
for $\rho$. Add $10^{-9}$ to get the corresponding upper endpoint.

| Base | $D$ | $P$ | $L$ | $h$ | Vertices | Arcs | Lower endpoint |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 10 | 4 | 4 | 1 | 46 | 68 | 1.749660268 |
| $2^m$, $m\ge1$ | 10 | $2m+2$ | $2m+2$ | 1 | 36 | 50 | 1.631144974 |
| 3 | 86 | 20 | 10 | 6 | 58 | 76 | 1.244119892 |
| 3 | 86 | 20 | 20 | 6 | 1,190 | 1,260 | 1.244136516 |
| 6 | 110 | 12 | 4 | 3 | 6 | 9 | 1.651736555 |
| 6 | 110 | 12 | 8 | 3 | 60 | 98 | 1.746063865 |
| 9 | 104 | 10 | 5 | 2 | 424 | 530 | 1.461296912 |
| 9 | 104 | 10 | 10 | 2 | 47,282 | 70,012 | 1.632417903 |
| 11 | 56 | 6 | 6 | 1 | 172 | 202 | 1.213751738 |
| 11 | 56 | 6 | 12 | 1 | 41,144 | 43,376 | 1.327290804 |

The counts apply separately to each graph. They cannot be added
without checking overlaps. In the power-of-two row the graph is
independent of $m$. Section 4 proves its uniform validity. The
binary row uses additional arcs available in that base.

Even the smaller graphs improve on the growth factors for the
[three-symbol ternary code](ternary-lychrel.md) and the
[three-symbol base-six code](base6-orbits.md). These new graph
counts are separate from the Lean proofs of those two codes.
They also address a different counting question than the
[preimage bounds](paired-preimages.md), which allow mergers.

## 2. Validity by inserting opposite pairs

The initial seeds in bases 3 and 6 are $W(0)$ and
$A_{\emptyset}(0)$ in the two references above. For bases 9
and 11 use the even examples in the
[paired period certificate](../results/paired_periods.json)
with the following boundary data. For powers of two use
$`D_2=10\,(b-1)^3[b-2,b-1]\,0^3`$ from the
[uniform phase formulas](power-of-two-family.md#2-the-complete-phase-words).
Parentheses with an exponent in the table indicate concatenation.

| Base | End width | Overflow bits for $P$ steps | Carry bits |
| ---: | ---: | --- | --- |
| $2^m$ | 2 | $(0^m1)^2$ | $(0^m1)^2$ |
| 3 | 7 | $(00111)^4$ | $(11010)^4$ |
| 6 | 5 | $(01)^6$ | $(10)^6$ |
| 9 | 46 | $(00011)^2$ | $(00001)^2$ |
| 11 | 7 | $(001)^2$ | $(011)^2$ |

At phase $i$ separate the two ends $`X_i,Y_i`$, the padding pairs,
and a core $C_i$. The core has fixed even length $`D-2|X_i|`$
plus the parity of the number of preceding overflows. On an
overflow the center has mode H if its width was even and L if
odd. On all other steps it has mode O. A padding pair is added
precisely on L. Write $(u,d)$ for $(1,0),(0,1),(0,0)$ in H, L, O.
At that phase let $c$ be the carry bit and set
```math
\alpha=b^u c-1,\qquad \beta=1-b^d(1-c).
```
The core satisfies
```math
[C_i]+[C_i^*]+\alpha b^{|C_i|}+\beta=b^d[C_{i+1}]. \qquad\text{(1)}
```
This follows by [removing neutral padding](paired-periods.md#3-realigning-at-the-center).
The ordinary baseline identities hold with any initial padding
by the cited proofs. The verifier also checks (1) and the quadratic
identities at 0, 1 and 2 padding pairs. The exterior carries and
the mismatch in $`X_i,Y_i`$ remain valid for any new core of the
same parity satisfying (1). Indeed reattaching padding and the
ends reverses the removal. In the exterior the two coefficients
in the end equation vanish separately, as is seen by varying the
baseline padding length.

Repeat the periodic boundary data for $L$ steps starting at
phase zero. At a graph vertex store one cut $`(a_i,d_i')`$ per
step, starting at the root of neutral cuts $`(\alpha_i,\beta_i)`$.
For an arc to cuts $`(A_i,B_i)`$ let $`(y_i,x_i)`$ be the high
and low digits of the inserted pair at phase $i$ and $`q_i=y_i+x_i`$.
Require, cyclically modulo $L$,
```math
A_i=q_i+b a_i-b^{u_i}y_{i+1},\qquad
b B_i=q_i+d_i'-b^{d_i}x_{i+1}. \qquad\text{(2)}
```
These are precisely the [radial equations](paired-periods.md#2-why-a-finite-graph-suffices-at-the-outside).
A path $w$ from root to root inserts its high digits in path order
immediately outside the core, its low digits in reverse path order.
Apply (2) from the last edge to the first to obtain (1) for the
larger core. This works at every time, including across the wrap
of either period. At every phase the fixed ends still disagree.

Each arc has unique labels. At L the input sum is $b-1$ if
$`d_i'\in\{1,1-b\}`$ and $`-b a_i-d_i'`$ otherwise. Indeed $`q_i+d_i'`$
is divisible by $b$ and the high digit in (2) must be legal.
From that sum the two divisions in (2) determine the next pair
and thus the next sum. The root loop $z$ inserts one padding pair
with high digit $(b-1)c_{i-1}$ at phase $i$. It is ordered first
in the indexing algorithm.

## 3. Exact removal of duplications

At a fixed phase-zero length the word determines its path. Compute
ordinary additions for $L$ steps. The positions of the ends and
padding are known, so the labels of every inserted pair are known
at all phases. Starting at the root, (2) now determines every
successive cut. There are no parallel copies of the same arc.

Within a given row, phase zero can be recognized from the two ends,
length parity, and central $`D-2|X_0|`$ digits when the length is even.
In base three the other possible even phase with matching ends is
10. In base six the possibilities are 4 and 8. The respective cores
differ. In bases 9 and 11 the ends and parity alone suffice. In a
power-of-two base only $D$ and $A$ begin with 10, and only $D$
is even in length. These tests ignore inserted pairs. It follows
that any meeting can be advanced to a simultaneous phase zero.

Let $\sigma$ rotate each vertex by $P$ time positions, reading
the entry at $i+P$ as the new entry at $i$. It preserves the root
and all arcs, as explicitly checked. Under $T_b^P$, the phase-zero
word for $w$ therefore becomes that for
```math
z^h\,\sigma(w). \qquad\text{(3)}
```
This operation is injective. Its image consists of all walks
beginning with $h$ padding loops. Repeatedly delete such a prefix
and apply $\sigma^{-1}$ to the remainder. This terminates and
classifies intersections exactly by the resulting path. In particular
two distinct reduced paths can never meet.

For the zero-one adjacency matrix $M$ set
```math
F(x)=\bigl[(I-x M)^{-1}\bigr]_{00}.
```
Then $`[x^k]F`$ counts all paths and $`[x^k]\,(1-x^h)F`$ counts the
representatives. For the six-state graph this gives
$F=(1-x^3)/(1-x-2x^3+x^6)$. Strong connectivity and the root loop
give primitivity. Perron-Frobenius gives a positive main term
$C\rho^k$ for all walks and $C(1-\rho^{-h})\rho^k$ for representatives.
Each stated bound follows from a positive integer vector $v$
with $\ell v\le Mv\le u v$. All coordinates are checked by integer
inequalities. No rounding in the iteration must be trusted.

For example the base-six eight-step graph has 330 walks of length 13.
Of these 259 have no removable prefix, and 322 of the 330 are
fixed by $\sigma$. At every smaller length all walks are fixed.
The other eight therefore have a genuine two-cycle of inserted
blocks at the 12-step sampling times. They return with six new
padding pairs at 24 steps. A return with unchanged block and
increased padding requires a phase zero, so 24 is their least
such return. Index 258 is one of the eight. The generator uses
zero-based indices and shortest representatives by default.

~~~sh
python3 -B scripts/paired_orbit.py 6 13 --count
python3 -B scripts/paired_orbit.py 6 13 --count --all-paths
python3 -B scripts/paired_orbit.py 6 13 258 --step 24
python3 -B scripts/paired_orbit.py 3 22 1 --period 10
python3 -B scripts/paired_orbit.py 1024 8 6
~~~

## 4. One graph for every power of two

Use the 36 base-four vertices and 50 arcs in the
[orbit report](../results/paired_orbits.json), storing successive
$(a,d')$ in chronological order. For each half of a vertex in
modes O,O,H or O,O,L, replace the first O by $m-1$ copies, keep
the second O and update the shifted coordinate. On H lift
$a=2,3$ to $b-2,b-1$. On L lift $d'=-2,-3$ to $2-b,1-b$.
Leave the other entries unchanged. The root goes to the root.
For $m\ge2$ the vertex map is injective since the four possible
shifted values remain distinct. In binary omit the first O in
each half and check the 36 vertices and 50 labels directly.

Here is a finite symbolic proof for all remaining exponents.
Use affine pairs of integers in $s=(b-4)/4$. Begin at the final L
and solve (2) for one step. In L the low digit is
$(q+d')/b-B$. In H the high digit is $a+(q-A)/b$. In each such
division check that the numerator has equal intercept and slope,
both divisible by four. Thus there is no residual dependence on
$s$ in the quotient. Other multiplications by $b$ act on constants.

On a group of repeated O entries set
```math
q_* = b(B-a)-d'+A.
```
The recurrence is $`q'-q_*=2(q-q_*)`$. Check that the starting
displacement $`\delta=q-q_*`$ has zero slope. For $m-1$ steps the
last input sum is $`q_*+(b/4)\delta`$ and the last output is
$`q_*+(b/2)\delta`$. Both digits are affine in the input sum.
Checking the first and last inputs therefore suffices. For each
digit $v$, check that both coefficients of $v$ and of $b-1-v$
are nonnegative. Finally handle the remaining single O normally,
continue through H and the other half, and compare both coefficients
of the final and initial sums.

The [symbolic checker](../scripts/verify_power_lift.py) performs
this finite test on every edge. All phase-zero digits in this
graph belong to $`\{0,1,b-2,b-1\}`$, with exactly the base-four
pattern of equality for $m\ge2$. This last property also gives
a uniform [literal tensor rank](orbit-tensor.md).

## 5. Reproduction and scope

~~~sh
python3 -B scripts/verify_paired_orbits.py
~~~

The [C++ engine](../scripts/paired_orbits.cpp) searches centered
cuts, retains the root component, supplies positive vectors and
unranks paths by exact suffix counts. The
[Python verifier](../scripts/verify_paired_orbits.py) checks every
cut, label, rotation, connectivity and spectral inequality. It
also verifies coefficients through degree 48 and indexed examples
against ordinary addition. The [word evaluator](../lychrelf/orbit_blocks.py)
uses the two time residues to construct a remote phase directly.

For the ternary $L=20$ row the forward exhaustion exceeded 32
million states. The reported graph is a **subgraph** found by two
searches to radial depth 57. To reverse an edge swap H and L,
replace each cut $(a,d')$ by $(-d',-a)$ and interchange the two
digits. Equation (2) then gives the reversed edge. Join the two
balls at equal cuts, retain the corresponding routes to and from
the root and take the induced valid arcs. The combined searches
visited 7,621,522 states with both roots counted. All conclusions
apply to the explicit graph. There is no completeness claim for
arbitrary insertion rules or for Lychrel numbers in general.

Treating the membership of the inserted literal pairs as a tensor
gives [field-independent ranks and exact costs](orbit-tensor.md).
The [approximation theorem](orbit-entropy.md) also handles these
same languages, including their shortest representatives.
