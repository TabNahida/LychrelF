# A four-state preimage language and the radius-four core exclusions

**English** · [简体中文](core-image-language.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

There is an exact deterministic four-state recognizer for fixed-width
words of the form

```math
H_{b,n}(z)=z+R_n(z)+1<b^n,\qquad0\le z<b^n. \qquad\text{(1)}
```

It reads opposite digit pairs from the outside inward. It also gives
the exact number of preimages z as a product of simple integer factors.
This is a regular language of **folded digit pairs**, with a separate
center check; no ordinary left-to-right regularity claim is made.

Every normalized core-map image belongs to this language. In particular,
every member of any normalized core cycle belongs to it, independently
of the period. Membership is only a necessary condition for the special
core map F: an arbitrary preimage under H need not satisfy F's separate
first-addition equation.

Using the recognizer as an early constraint in the longer-return graph
completes the radius-four cases in bases **14, 20, 24, and 36**:

```math
\boxed{F^8(W)\ne E^4(W)\quad\text{for every core width},
       \qquad E(W)=(b-1)W0.} \qquad\text{(2)}
```

All intermediate maps are required to be defined. Equation (2) excludes
a sixteen-step ordinary reverse-and-add return in this shell-core
architecture. It does not exclude arbitrary Lychrel trajectories, other
architectures, or every longer period. No new Lychrel family or novelty
claim follows from the recognizer.

The later [exact normalized-image theorem](core-exact-image-language.md)
also remembers the first addition and proves a finite padding bound.
It gives a strictly smaller necessary language and complete radius-five
exclusions, raising the next possible ordinary period to twenty-four.

## 2. The carry state is forced by the output pair

Number digits and addition carries from the least significant end.
For (1), the initial carry is k_0=1, accounting for the increment, and
the terminal carry is k_n=0, accounting for the absence of overflow.
At inward depth i let

```math
(\alpha,\beta)=(k_i,k_{n-i}),\qquad
(\alpha',\beta')=(k_{i+1},k_{n-1-i}).
```

The two opposite input digits have a common raw sum S. If the output
digits at this pair are l on the low side and h on the high side, then

```math
l=S+\alpha-b\alpha',\qquad
h=S+\beta'-b\beta. \qquad\text{(3)}
```

Subtracting the equations gives

```math
D=h-l+\alpha+b\beta=\beta'+b\alpha'. \qquad\text{(4)}
```

There are only four possible values:

```math
D\in\{0,1,b,b+1\}. \qquad\text{(5)}
```

They are distinct for every b>=2, so the next carry pair is uniquely
determined when it exists. Equivalently,

```math
(\alpha',\beta')=\mathrm{divmod}(D,b), \qquad\text{(6)}
```

and both entries must be bits. Finally require

```math
S=l-\alpha+b\alpha',\qquad0\le S\le2b-2. \qquad\text{(7)}
```

Thus the four states are the carry pairs (0,0), (0,1), (1,0), (1,1),
with initial state (1,0). A missing transition rejects the word.
Checking (7) is essential: a formally valid difference in (5) alone
does not guarantee that a pair of input digits has the required sum.

## 3. Exact centers and the product formula

After all complete opposite pairs are read, an even-width word is
accepted precisely when alpha=beta: the two fronts describe the same
central carry. For an odd-width word with output center digit d, its
preimage center digit z_mid must obey

```math
2z_{\mathrm{mid}}=d-\alpha+b\beta. \qquad\text{(8)}
```

The right side must therefore be even and lie between zero and 2b-2.
When it exists, z_mid is unique. The empty word is rejected because
its initial carries one and zero do not meet; H_(b,0)(0)=1 also lies
outside width zero directly.

For an accepted pair with raw sum S, the number of ordered digit pairs
(z_low,z_high) is

```math
C_b(S)=\min(S,b-1)-\max(0,S-b+1)+1. \qquad\text{(9)}
```

The carry sequence has already been forced by the output word. Different
opposite pairs use disjoint digit positions, and every pair choice with
sum S satisfies the same two column equations. Therefore the exact
number of fixed-width preimages is

```math
\boxed{P_b(W)=\prod_{\text{opposite pairs}}C_b(S_i)} \qquad\text{(10)}
```

when every pair and the center pass, and zero otherwise. This proves
sufficiency as well as necessity: independently choose any digit pair
with each required sum, and use the unique central digit when needed.
All carries then fit together and every column of (1) is satisfied.
Leading zero digits are allowed in both W and its preimages.

## 4. Padding preserves membership and multiplies multiplicity by b

The padding E(W) has outer digits h=b-1 and l=0. From initial state
(alpha,beta)=(1,0), equations (4)--(7) give

```math
D=b,\qquad(\alpha',\beta')=(1,0),\qquad S=b-1.
```

The padding pair is therefore a self-transition of the initial state,
with exactly C_b(b-1)=b possible preimage pairs. The remaining word is
read from exactly the same state as before. Consequently

```math
\boxed{P_b(E(W))=bP_b(W),\qquad
       P_b(E^s(W))=b^sP_b(W).} \qquad\text{(11)}
```

This holds also when the count is zero, including empty W. In particular
membership is equivalent before and after stripping any number of
padding pairs.

Every defined core-map output is

```math
F_{b,\ell}(w)=z+R_{\ell+1}(z)+1<b^{\ell+1}
```

for its valid intermediate z. It is therefore an H-image. Equation (11)
shows that its normalization is still an H-image. This establishes the
period-independent necessary condition used here. The earlier
[endpoint theorem](core-endpoint-dynamics.md) is the first exposed
nonpadding transition of this same carry language; the present result
checks all subsequent opposite pairs as well.

## 5. At most two high digits are possible at each layer

Fix a low output digit l and the current carry pair. Solving (4) for
the matching high digit gives

```math
h=l-\alpha-b\beta+\{0,1,b,b+1\}. \qquad\text{(12)}
```

An interval of b consecutive integers can contain at most two members
of this translated set: any three span at least b, whereas the digit
interval [0,b-1] has span b-1. The sum check (7) can only remove choices.
Hence at every inward layer there are **at most two** legal high digits,
even in large bases. Their next carry states are forced, not guessed.

This gives a practical early constraint in a folded return graph. The
full target equation already implies image membership, but it exposes
the corresponding last-phase carry constraints only after a delay of
r radial layers caused by the target padding E^r. Reading the image
language directly on W applies a necessary consequence earlier.

## 6. Alignment with the existing folded graph

The new graph retains the previously proved
[phase rotation, endpoint front, backward arithmetic, and safe dead-end
deletion](core-endpoint-graph-reduction.md). It adds only the two virtual
carry bits for the H-preimage recognizer.

At the start of actual inward stage i, the old folded graph has already
read input low digit l_(i-1), while the matching high digit h_(i-1)
is selected by the next edge. The virtual recognizer has consumed the
preceding i-1 complete pairs. Therefore it checks

```math
(l_{i-1},h_{i-1}), \qquad\text{(13)}
```

using the **last low digit already stored in the source queue**, rather
than the new low digit l_i selected on that same edge. The new low digit
is queued for the following layer. This one-column alignment matters
because the original core map contains a shifted reversal.

At an odd center of width 2i-1, the remaining center is the last stored
low digit l_(i-1); equation (8) is checked with the current virtual
carries. At an even center of width 2i, the edge has just checked the
last actual pair (l_(i-1),h_(i-1)), and its new virtual carries must
coincide. The existing even-center test separately handles the duplicated
middle input digit used by the original folded encoding.

Each accepted return core has an H-preimage, so its uniquely determined
virtual carry sequence passes every prefix and center test. Conversely,
the original exact core equations and center tests are unchanged; any
accepted path is still a valid return. Thus this filter preserves the
**accepted word language for the chosen before-absorption phase**.
The earlier rotation theorem continues to relate that language to the
existence of a return in any phase or padding convention.

The implementation is
[`core_image_language.py`](../lychrelf/core_image_language.py), used by
[`image_filtered_core_returns.py`](../scripts/image_filtered_core_returns.py).
The new transition generator retains every decomposition of an allowed
input sum into the new low digit and one of the allowed high digits.
The backward arithmetic tables remain a separate necessary constraint.

## 7. Complete radius-four graphs and the short-width dependency

The first radius-four run used limits of 10,000 states and ten seconds
per base. All four graphs completed within those limits:

| Base | Retained states | Retained edges | Certified dead edges deleted |
|---|---:|---:|---:|
| 14 | 547 | 546 | 62,564 |
| 20 | 102 | 101 | 13,495 |
| 24 | 108 | 107 | 10,381 |
| 36 | 77 | 76 | 11,944 |

No accepted odd center, even center, or witness was found. The archive
is [`image_filtered_radius4_graphs.json.gz`](../results/image_filtered_radius4_graphs.json.gz).
No comparison claiming that the unfiltered radius-four graph must be
large is made; the reusable image-language theorem was derived before
this first bounded radius-four experiment.

The folded queues cover input widths at least 2r-1=7. The all-width
conclusion also uses the already independently audited
[period-independent termination theorem](normalized-core-termination.md):
there is no normalized cycle touching widths zero through six in any
of these four bases. Any short hypothetical return rotates to a cycle
member; the same theorem excludes it. These short cases are therefore
covered by a prior stronger result rather than repeated scalar searches.

Each graph record names that dependency and its audit source. The new
validator checks the dependency's completed-width statuses and verifies
the archived source hash recorded by its independent audit. This hash
identifies the reused computation; it does not replace the prior full
digit-map recomputation. The script will not report an all-width
exclusion if a future radius requires short widths beyond that theorem:
its status explicitly leaves those widths unresolved.

Combining complete graphs for widths at least seven with the stated
short-width theorem proves (2). With the previous radii one through
three exclusions, a return in these four bases would require radius
at least five, hence ordinary reverse-and-add period at least twenty
within this exact architecture. No radius-five search is performed here.

## 8. Independent validation

[`validate_core_image_language.py`](../scripts/validate_core_image_language.py)
uses two separate levels of verification.

First, it enumerates all candidate preimages and all possible outputs
in a stated finite set of bases and widths. Direct integer reversal
supplies the true output multiplicities; these agree with the product
formula on **288,353** output words. It also checks **20,140** padding
multiplicity identities and all **540** selected high-digit sets by
enumerating the four inner carry pairs directly.

Second, it checks every one of the **834** retained states in the four
complete radius-four graphs. Unrestricted outgoing edges are regenerated
by the earlier forward carry generator. Independent endpoint-front
checks and direct enumeration of the four virtual inner carry pairs
must produce exactly the edge set returned by the new generator.
Odd and even virtual centers are recomputed from literal carry equations.

All **99,214** filtered edges are audited. Every one of the **98,384**
deleted edges is independently shown to fail both immediate center
conditions and to lead to a state with no arithmetic continuation, using
forward low-digit propagation rather than the generator's backward
tables. Explicit breadth-first traversal verifies reachability of every
saved state, and every state is expanded.

Finally, **36** accepted-count comparisons agree with direct integer
enumeration of **5,300** words. They cover binary radii one through four
and additional small-base cases, preserving **nine** positive accepted
words. These controls exercise both center parities, the delayed pair
alignment, and returns whose primitive period divides the chosen radius.
The complete record is
[`core_image_language_validation.json`](../results/core_image_language_validation.json).

```bash
python3 scripts/image_filtered_core_returns.py \
  --bases 14 20 24 36 --radius 4 --max-states 10000 --max-seconds 10 \
  --output results/image_filtered_radius4_graphs.json.gz
python3 scripts/validate_core_image_language.py
```

The new necessary language is independent of the return radius, but its
membership alone does not force termination or a return. The complete
negative graph conclusions in this note remain fixed-radius statements.
