# Exact normalized core images and a finite padding bound

**English** · [简体中文](core-exact-image-language.zh-CN.md) · [Topic index](topics.md)

## 1. Results and scope

The earlier [four-state language](core-image-language.md) recognizes
fixed-width values $`H_n(z)=z+R_n(z)+1<b^n`$. It remembers only the
second addition in the core map. Remembering the first addition gives
an **exact** description of normalized core-map images, uniformly in
the word width and without fixing a return period.

The description has at most 64 subset states and exact center rules.
There is also a finite padding theorem. For every word $W$, including
leading zeros, the following statements are equivalent in an even base:

```math
\exists s\ge0,\ E^s(W)\in\mathrm{im}\,F
\quad\Longleftrightarrow\quad
E^3(W)\in\mathrm{im}\,F. \qquad\text{(1)}
```

For odd bases, replace $E^3$ by $E$. Here
$E(W)=(b-1)W0$ and every use of $F$ requires both intermediate widths
to be valid. Thus a normalized word of width $n$ is a normalized image
if and only if it has a predecessor of width at most $n+5$ in even
bases, or at most $n+1$ in odd bases. This is a bound for finding one
predecessor, not a bound on all possible predecessors or future widths.

The exact language is strictly smaller than the H-image language. In
every even base, the fixed-width word `001101` has two H preimages but
has no normalized F predecessor at any width. It nevertheless passes
the earlier normalized endpoint test and the base-plus-one checksum.

Using the stronger necessary language, the explicitly capped
radius-five experiment completed in bases 14, 20, 24, and 36:

```math
\boxed{F^{10}(W)\ne E^5(W)\quad\text{at every core width}.} \qquad\text{(2)}
```

This excludes twenty-step ordinary reverse-add returns inside the
existing shell-core architecture. Together with the prior radii one
through four, any return in that architecture now requires radius at
least six, hence ordinary period at least twenty-four. The language
theorem is period-independent; equation (2) is a fixed-radius result.
Neither implies termination of all trajectories or nonexistence of
general Lychrel numbers in these bases.

## 2. Rewriting both additions without a signed offset

For an input core $w$ of width $\ell$, put $n=\ell+1$, $B=b^n$,
and $c=b^\ell-1-w$. Regard $c$ as a width-$`n`$ word with a leading
zero. The exact complement calculation gives

```math
t=c+R_n(c)+1,
\qquad z=B-1-t,
\qquad F(w)=z+R_n(z)+1. \qquad\text{(3)}
```

Indeed $`R_n(c)=bR_\ell(c)`$, and substituting the digitwise complement
of $w$ gives

```math
B-1-t=w+bR_\ell(w)+b-1-b^\ell.
```

The first quantity in (3) is at least one. Requiring $`t<B`$ is exactly
the original condition $`0\le z<B`$. Requiring the second incremented
addition not to overflow is exactly the remaining F-domain condition.
Thus a raw F preimage is equivalent to a pair of width-$`n`$ H additions
with a digitwise complement between them, and with the original
$c$ having top digit zero. Both additions have exterior carries
$(1,0)$.

## 3. The first-layer carry subset

The final output $W$ uniquely determines the second-addition carry
path by the earlier H recognizer. At one radial pair, let its carries
be $(\alpha,\beta)$ outside and $(\alpha',\beta')$ inside, and let
the output digits be $l,h$. The intermediate pair sum is

```math
S=z_l+z_h=l-\alpha+b\alpha'. \qquad\text{(4)}
```

Now retain a possible first-addition carry pair $(a,c)$, and try an
inner pair $(a',c')$. Let $T$ be the sum of the two original input
digits in $c$. Because $`t_l=b-1-z_l`$ and $`t_h=b-1-z_h`$,

```math
t_l=T+a-ba',\qquad t_h=T+c'-bc.
```

Subtracting gives

```math
\Delta=z_l-z_h=c'+ba'-a-bc. \qquad\text{(5)}
```

Consequently every possible local transition is determined exactly by

```math
z_l=\frac{S+\Delta}{2},\qquad
z_h=\frac{S-\Delta}{2},\qquad
T=b-1-z_l-a+ba'. \qquad\text{(6)}
```

Accept this local choice precisely when the halves are integers,
$`0\le z_l,z_h<b`$, and $0\le T\le2b-2$. There are only four
possible inner carry pairs to test for each outer carry pair.

These conditions are sufficient: every integer $T$ in the permitted
range is the sum of two base-$`b`$ digits, and substituting (6) reproduces
both columns of the first addition. Carries shared with neighboring
pairs are exactly the stored state. No additional cross-pair condition
is omitted.

For a known subset $M$ of possible first-layer carry pairs, propagate
the union of all permitted inner pairs. The complete deterministic
state consists of the second-layer pair and this subset, so there are
at most $4\cdot2^4=64$ states. An empty subset rejects. The language
is regular in the **folded pair encoding**; this is not a statement
about an ordinary left-to-right digit encoding.

## 4. Exact multiplicities and centers

For a raw F image, start both layers at $(1,0)$. At the first pair,
the original top digit of $c$ is zero, so require $T\le b-1$ and
give the transition multiplicity one. At every subsequent pair, the
number of original digit choices is

```math
C_b(T)=\min(T,b-1)-\max(0,T-b+1)+1. \qquad\text{(7)}
```

Propagate counts over the four first-layer carry states, multiplying
by (7) and summing alternative paths. This counts original F inputs,
not merely intermediate H preimages. A fixed original input has a
unique carry path, so distinct paths cannot double-count it.

At an even center, the second-layer carries must meet, and an allowed
first-layer state must also be diagonal: $(0,0)$ or $(1,1)$.

At an odd output center digit $d$, first require

```math
z_{\mathrm{mid}}=\frac{d-\alpha+b\beta}{2}\in\{0,\ldots,b-1\}.
```

Put $`t_{\mathrm{mid}}=b-1-z_{\mathrm{mid}}`$. For a first-layer state $(a,c)$,
the original center exists precisely when

```math
\frac{t_{\mathrm{mid}}-a+bc}{2}\in\{0,\ldots,b-1\}. \qquad\text{(8)}
```

It is then unique. In the raw width-one case, this original center
must additionally be zero because it is the padded leading digit.
That special case admits exactly the empty binary input with output
digit one. Width zero has no F preimage. These conditions complete the
necessity and sufficiency proof of the multiplicity algorithm.

## 5. Why finitely many padding pairs cover every predecessor width

For an E pair, the second-layer output digits are $(l,h)=(0,b-1)$.
Its outer carry pair $(1,0)$ returns to $(1,0)$ and (4) gives $S=b-1$.
Thus arbitrary output padding affects only the first-layer subset.

Applying (5)--(6) at $S=b-1$ gives the following exact tables. Carry
pairs are written as two bits.

| First-layer outer pair | Inner pairs, even base | Inner pairs, odd base |
| --- | --- | --- |
| 00 | 01 | 00 |
| 01 | 01, 11 | 01, 10 |
| 10 | 00, 10 | 01, 10 |
| 11 | 10 | 11 |

These tables follow by checking the four values of
$\Delta=b(a'-c)+c'-a$. Its parity must agree with $b-1$ and its
absolute value cannot exceed $b-1$. The remaining bound on $T$ in
(6) retains exactly the displayed entries. The even-base table also
holds for base two; the odd-base table applies to all odd bases at
least three.

At the *first* padding pair, the original high-zero restriction
$T\le b-1$ must still be imposed. Starting from 10, its possible
inner states are

```math
\{00,10\}\quad(b\text{ even}),\qquad
\{01,10\}\quad(b\text{ odd}).
```

For even bases the successive subsets are therefore

```math
\{00,10\}\ \longrightarrow\ \{00,01,10\}
\ \longrightarrow\ \{00,01,10,11\}, \qquad\text{(9)}
```

and the last subset is fixed by the table. In odd bases, $`\{01,10\}`$
is already fixed after the first pair.

Each displayed state is realized by an actual local digit choice, not
just by a necessary carry condition. Therefore every path starting
from the final subset can be prefixed by three actual E pairs in an
even base, or one in an odd base, including a valid original top zero.
Conversely, every positive padding depth reaches a subset of that
final subset. A zero-padding raw preimage begins at state 10, which
is also included; dropping its outer top-zero restriction only enlarges
the language already realized at the saturated positive depth.

This proves (1) and its odd-base counterpart. For normalized W,
existence of a raw predecessor of $E^s(W)$ is exactly existence of a
normalized F predecessor: normalize the input using the previously
proved padding/domain equivariance, then normalize its output.
The raw predecessor at saturated depth has width $n+2s-1$, proving
the stated $n+5$ and $n+1$ bounds. Source normalization can only
decrease that width.

The theorem does not say that padding has a fixed effect on preimage
*counts*. It stabilizes Boolean existence, which is the condition
needed for recurrent cores.

## 6. A strict obstruction and a failed shortcut

An exploratory check through width four found no difference between
the saturated exact image and H image in even bases. That finite
agreement suggested a possible surjectivity shortcut; it is false.
The complete carry-subset exploration exposed the width-six word
`001101`.

Reading it from outside inward gives output pairs $(1,0),(0,0),(1,1)$.
The forced second-layer carry path is

```math
10\longrightarrow00\longrightarrow00\longrightarrow00,
```

with intermediate sums $S=0,0,1$. Its H multiplicity is
$`C_b(0)C_b(0)C_b(1)=2`$. In every even base the first-layer subsets are

```math
\{00,01,10,11\}
\xrightarrow{S=0}\{00,01,11\}
\xrightarrow{S=0}\{00,11\}
\xrightarrow{S=1}\{01,10\}. \qquad\text{(10)}
```

There is no diagonal state at the even center, so the exact image
rejects. The word is already normalized, has leading digit zero and
last digit one, and its value $b^3+b^2+1$ is $1$ modulo $b+1$, as
required for an even-width return candidate. Thus this obstruction
adds information beyond those earlier necessary conditions.

The new language checks existence of one normalized predecessor.
Requiring a predecessor that itself belongs to the image language, or
an arbitrarily long backward chain, is a further question. No result
about such repeated image intersections is assumed here.

## 7. Integration into the longer-return graph

The extra first-layer mask is appended to the previous image-filtered
state. At a transition, the output pair being recognized consists of
the last low digit already queued in the source and the newly supplied
high digit. This is the same delayed alignment as in the preceding
four-state filter; pairing with the newly supplied low digit would be
incorrect.

Equation (4) then supplies S, and (6) advances the mask. An empty mask
has no possible center completion and is discarded. The odd center
uses the queued low center digit with both carry layers; the even
center uses the mask and second-layer carries *after* the closing
edge. All original arithmetic center equations remain in force.

Every normalized cycle member is an actual normalized image, so this
filter preserves every return admitted by the shell-core architecture.
As before, the endpoint theorem rotates the selected phase to
immediately before padding absorption. The new invariant therefore
justifies a bounded radius-five test; it was established before that
test rather than inferred from its negative outcome.

## 8. Radius-five experiment and complete short-width coverage

The graph experiment used caps of 10,000 states and ten seconds per
base, checked between whole state expansions. All four graphs
completed within those caps, with no accepting centers:

| Base | States | Retained edges | Certified dead edges deleted |
| --- | ---: | ---: | ---: |
| 14 | 3,635 | 3,634 | 1,202,089 |
| 20 | 748 | 747 | 300,232 |
| 24 | 531 | 530 | 213,565 |
| 36 | 505 | 504 | 186,243 |

The folded graph covers core widths at least nine. The prior
[normalized termination certificate](normalized-core-termination.md)
covers widths zero through six in every listed base and width seven
in base fourteen. Its independently audited source is reused, not
inferred from a fresh bounded run.

Every remaining short width was enumerated from the exact image
language at the selected phase with last digit $\lceil b/2\rceil$.
Both return checksums were applied before direct scalar iteration:

| Base | Width | Exact-image candidates | Scalar return checks |
| --- | ---: | ---: | ---: |
| 14 | 8 | 19,657 | 1,512 |
| 20 | 7 | 30,420 | 78 |
| 20 | 8 | 59,281 | 3,120 |
| 24 | 7 | 53,016 | 94 |
| 24 | 8 | 103,777 | 4,512 |
| 36 | 7 | 181,476 | 695 |
| 36 | 8 | 357,841 | 51,120 |

Each new width had separate caps of one million emitted image
candidates and ten seconds. All completed, and every scalar check
failed to return. These are phase-selected fixed-radius exclusions;
they do not extend the earlier arbitrary-period termination theorem
to widths seven or eight.

No radius-six experiment was performed. No claim that the exact image
filter was indispensable for radius five follows merely from this
completed run; the result is the new necessary theorem and the
separately checked graph certificate.

## 9. Validation and reproducibility

The implementation is
[`core_exact_image.py`](../lychrelf/core_exact_image.py). The language
audit in
[`core_exact_image_validation.json`](../results/core_exact_image_validation.json)
passed:

- 75,800 direct raw predecessors and 634,212 output-multiplicity checks;
- 6,396 complete local transition sets reconstructed from literal
  column equations;
- the exact padding tables and fixed subsets in bases two through 100;
- 467,770 directly evaluated input cores and 7,636 complete normalized
  target-membership comparisons;
- 608,550 padding-count comparisons and 101,425 complete word-generator
  membership comparisons.

An independent mathematical review also checked the complement
identity, the leading-zero restriction, both center rules, saturation
in both base parities, and the uniform obstruction (10), including
the width-one exception. It found no gap.

The graph generator stores the complete graphs in
[`exact_image_filtered_radius5_graphs.json.gz`](../results/exact_image_filtered_radius5_graphs.json.gz).
Its separate validator reconstructs all transition sets by forward
column enumeration, without the generator's backward arithmetic
tables; independently checks both centers; certifies every deleted
dead edge by forward reachability; and verifies every stored state is
reachable. For new short widths it generates H words independently,
filters by the exact raw-preimage count after the proved finite
padding depth, uses the literal congruence equations, and reruns the
scalar map. The prior short-width audit's source hash is verified.

Positive controls compare complete accepted counts with literal word
enumeration, including binary radius-four returns. The graph audit
result is saved in
[`exact_image_radius5_validation.json`](../results/exact_image_radius5_validation.json).
It passed all 5,419 complete transition sets, 1,907,544 filtered edges,
and 1,902,129 independently certified dead-edge deletions. Short-width
recomputation covered 805,468 exact-image candidates and 61,131 scalar
return checks. There were 36 accepted-count comparisons over 5,300
literal words, preserving all nine positive controls.

```bash
python3 scripts/validate_core_exact_image.py
python3 -m unittest tests.test_core_exact_image -v
python3 scripts/exact_image_filtered_core_returns.py \
  --bases 14 20 24 36 --radius 5 \
  --max-states 10000 --max-seconds 10 \
  --max-short-candidates 1000000 --max-short-seconds 10 \
  --output results/exact_image_filtered_radius5_graphs.json.gz
python3 scripts/validate_exact_image_core_graphs.py
```
