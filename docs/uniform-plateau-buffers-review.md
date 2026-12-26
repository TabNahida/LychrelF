# Independent review of uniform plateau buffers

**English** · [简体中文](uniform-plateau-buffers-review.zh-CN.md) · [Topic index](topics.md)

The review found **no conceptual defect** in the exact insertion lemma,
its iteration for arbitrary insertion parity, or the residue-matched
infinite family. The claim is a counterexample to a fixed-history-plus-
residue implication. It does not establish seed reachability, an infinite
trajectory, or a Lychrel number.

The reviewed sources are [Uniform plateau buffers](uniform-plateau-buffers.md),
`lychrelf/uniform_plateau_buffers.py`, its generator and validator, and the
saved chain and orbit comparison. A separate audit,
`scripts/review_uniform_plateau_buffers.py`, imports none of their
production or validation routines. It verifies the original integer raw
maps and derives exact symbolic flank identities for every insertion
length in the explicit chain. Reviewed source hashes, including this
document and the review script, are saved in
`results/uniform_plateau_buffers_review.json`. Author-owned files remain
unchanged.

## 1. Continuation must be checked before using the compressed map

All words here are least significant digit first, with their stated
widths and zeros retained. Put $W=1+bV$, where $V$ has width $m$ and
$W$ has width $n=m+1$. Fixed-width reversal gives

```math
R_n(W)=b^m+R_m(V).
```

The intermediate quantity in the original raw map is consequently

```math
Z=W+bR_n(W)+b-1-b^n=b\bigl(V+R_m(V)+1\bigr)=bH.
```

If $`H<b^m`$, then $Z$ has zero outer digits in its fixed width $m+2$.
Hence $`R_{m+2}(Z)=bR_m(H)`$ and

```math
F_b(W)=1+b\bigl(H+R_m(H)\bigr).
```

This derives the compressed map from the original integer operation.
The terminal carry of the first addition is not optional bookkeeping:
if $H\ge b^m$, its leading digit is one, so the raw output's low digit
is two and the low-one plateau has ended. The definition of
`compressed_step` correctly rejects that case. The terminal carry of
the second addition is instead retained as the new highest compressed
digit, which may be zero or one; it is not a continuation rejection.

The review checks both intermediate width bounds directly on each
saved raw map and the final continuing map. It does not infer them
merely from agreement of low digits or from a congruence.

## 2. Why the protected length is exactly L minus three

Let $V=A x^L B$ with both flanks of length $p$ and $L\ge4$.
The constant input block occupies columns $p$ through $p+L-1$.
Its mirrored partner lies in the same interval, so its first-addition
pair sum is $2x$ at every one of those columns.

For even $b$, $2x$ cannot equal the critical value $b-1$. Writing
$c=\lfloor2x/b\rfloor$, either possible incoming carry therefore
produces the same outgoing carry $c$. The first central output digit
may depend on the incoming carry, but columns $p+1$ through $p+L-1$
all equal

```math
h=2x+c-bc=2x-(b-1)c.
```

The reflected overlap of these guaranteed $h$ digits is only columns
$p+1$ through $p+L-2$. In the second addition their pair sum is $2h$,
again noncritical because the base is even. The first such column resets
the carry to $d=\lfloor2h/b\rfloor$. Thus the guaranteed output
interval is

```math
p+2,\ldots,p+L-2,
```

which has exactly $L-3$ digits, all equal to
$2h-(b-1)d=T_b(x)$. Its endpoint indices sum to $2p+L=m$, so it
is centered in the new compressed width $m+1$. The two remaining
output flanks each have length $p+2$.

This counts three separate boundary losses: one first-addition boundary,
the reflected loss at the opposite side, and one second-addition carry
reset. Replacing the exponent by $L-2$ or $L-1$ without additional flank
conditions would not follow from the proof.

### Both terminal carries and arbitrary parity

After the first constant block, the outgoing carry is fixed, so the
entire high flank of $H$ and its terminal carry are independent of $L$.
Continuation therefore agrees for every $L\ge4$ with the same $A,B,x$.
For continuing inputs, $H$ has fixed low and high flanks separated by
$h^{L-1}$. The second addition has another carry reset before its high
flank, making that flank and its terminal carry independent of $L$ as
well. In particular, the output's newly appended highest digit is
included in the fixed high flank.

No part of this reasoning pairs off or removes two central columns at
a time. It counts intervals directly and remains valid when the center
changes from odd to even length. This is why an arbitrary nonnegative
insertion $E$, rather than only an even $E$, is justified.

The endpoint digits $x=0$ and $x=b-1$ cause no exception to the carry
reset: they give stable carries zero and one respectively and remain
fixed under $T_b$. Interior digits map to the unique interior
representative of $4x$ modulo $b-1$, since four is a unit modulo the
odd number $b-1$. The review includes a small set of base-1634 terminal
controls with both endpoint center digits and continuing/exiting flanks,
rather than repeating the owner's exhaustive small-base sweep.

## 3. A separate symbolic proof of every expansion of the explicit chain

The saved ancestor is

```math
[1,0,0,852]\,22^{37}\,[1633,476,892].
```

The review reconstructs all eleven original integer raw maps and the
next output map. It independently verifies the protected centers and
both flanks at every phase. To avoid stopping at a finite check of
several insertion lengths, it then proves exact polynomial identities
for the flank templates.

For arbitrary least-first literal words $P,S$, center digit $x$, and
length $L$, put $`a=|P|`$ and $Q=b^E$. The integer value of
$P x^{L+E} S$ is

```math
\left(\mathrm{val}(P)-\frac{x b^a}{b-1}\right)
 +Q\left(\frac{x b^{a+L}}{b-1}
           +b^{a+L}\mathrm{val}(S)\right).\qquad\text{(1)}
```

Its fixed-width reversal has the same formula with $P,S$ replaced by
$\mathrm{rev}(S),\mathrm{rev}(P)$. This remains true with
unequal flank widths and with literal zeros at either endpoint.

For each phase, the review computes the unexpanded first sum $H$
directly as an integer. Its literal template is

```math
H=H_{\mathrm{low}}\,h^{L-1}\,H_{\mathrm{high}},
\qquad |H_{\mathrm{low}}|=p+1,\quad |H_{\mathrm{high}}|=p.
```

The fixed-width intermediate raw word is therefore represented by

```math
Z=[0]\,H_{\mathrm{low}}\,h^{L-1+E}
                          \,H_{\mathrm{high}}[0].
```

Its two zero endpoints account for the first terminal carry and the
raw multiplication by $b$. Applying (1) to the source, intermediate,
and target templates gives affine rational polynomials in $Q$.
The audit checks every coefficient of both identities

```math
Z(Q)=W(Q)+bR(W)(Q)+b-1-b^{n_0}Q,
```
```math
W'(Q)=Z(Q)+R(Z)(Q)+1,
```

where $n_0$ is the unexpanded source width. All template digits are
legal, their lengths are correct, and $Z$ has the required zero outer
digits. Thus these coefficient identities prove the original raw map
and its width bounds for **every integer $E\ge0$**, without assuming
that finitely many successful expansions imply an identity.

There are twelve symbolic step certificates: the eleven saved maps and
the final word's next continuation. Each checks two constant and two
linear coefficients, giving 48 exact rational equalities. The full
intermediate flanks and polynomial coefficients are retained in the
review JSON, making the all-insertion check reproducible independently
of the owner's compressed-step routine.

For the abstract iteration lemma, $L\ge3k+1$ guarantees that each
of the first $k$ inputs has center length at least four and the final
protected center remains nonempty. For this chain $L=37,k=11$, the
last center has length four and can support the separately checked next
map. The phase parameters $p_j=3+2j$ and $L_j=37-3j$ are correct.

## 4. Residue matching and the infinite family

At the unexpanded final width 55 the compressed residue is 550 modulo
1633, and the center digit is 390. Inserting $E$ digits changes the
actual residue to $550+390E$, while the required seed residue is

```math
q(55+E)=\frac{2(4^{53+E}-1)}3\pmod{1633}.
```

The order of four is 385: the claimed power is one, and dividing 385 by
each prime factor 5, 7, and 11 gives a nonunit power. Since
$\gcd(385\cdot390,1633)=1$, each fixed $E\bmod385$ gives exactly
one solution for its remaining quotient modulo 1633. This proves the
385-class arithmetic description in the source document.

The review checks it by a different finite calculation: update the
required residue by $q\mapsto4q+2$ and the actual residue by
$r\mapsto r+390$ while scanning every $`0\le E<628705`$.
Both residues return to their starting values after that interval.
The scan gives exactly the same 385 solutions as the saved congruence
table, with minimum $E=1574$. This verifies minimality within this one
fixed chain and its permitted center insertions. It does not establish
a minimum width among all plateau counterexamples or all possible
protected-center chains.

The full period $628705=385\cdot1633$ preserves both sides of the
matching equation. Selecting its smallest solution yields

```math
E_j=1574+628705j,\qquad n_j=1629+628705j,\quad j\ge0.
```

All 385 residue classes are part of the complete arithmetic
classification; the displayed family selects one class, rather than
claiming it is the only class. Distinct $j$ give different widths, so
the construction supplies infinitely many words. The symbolic identities
in Section 3 certify the required history at every one of those widths.

Because the period is odd, successive family members alternate insertion
parity. The proof already permits that change. The review separately
evaluates the final literal template modulo 1635 by alternating digit
sums, obtaining residue two at even compressed width and zero at odd
compressed width. It checks both parities without constructing words
hundreds of thousands of digits long. This agrees with the automatic
$\mathcal P_2$ residue argument and does not impose an additional
reachability condition.

The fixed final flanks retain compressed endpoints $(1630,1)$ and radial
sums beginning $`[1631,1633,1633,2146]`$. Thus the first noncritical inner
depth remains three and its drive remains one. The symbolic next-step
certificate also preserves the next compressed low digit 1630 for
every insertion length.

## 5. History, minimality, and off-orbit scope

The construction establishes eleven consecutive continuing raw
predecessors. It does **not** prove that eleven is the maximum possible
history of the constructed words; longer histories are not classified.
At the first matched width 1629, the maximal-history selector would
require 1627 predecessors. Eleven established predecessors and a
residue-inferred candidate ancestor cannot supply that missing premise.

For the first matched member, the saved `021` comparison is decisive:
raw width 1629 corresponds to saved input step 1626, whose compressed
endpoints are $(953,0)$ rather than $(1630,1)$. This proves that member
differs from the saved seed state. The review reads and checks that
frozen record; it computes no new seed iterate.

The subsequent members have widths beyond the compared seed record.
Neither their matching residues nor the insertion identity decides
whether they occur in the actual seed orbit. The source document
correctly withholds that claim. The infinite family alone also gives
no infinite forward trajectory with the displayed shape: each member
is a separate fixed-history construction.

The earlier unknown solver responses at smaller widths remain unknown
for those particular queries. A constructive wider counterexample
disproves the proposed all-width implication without changing the
status of those bounded solver outcomes. The mathematical result uses
the exact positive chain and the insertion identities, so no claim
depends on trusting a solver's negative response or on extending the
8190-map saved trajectory cap.

## 6. Reproduction and audit boundaries

Run:

```sh
python3 scripts/review_uniform_plateau_buffers.py
```

This produces `results/uniform_plateau_buffers_review.json` and leaves
the owner's artifacts untouched. The independent work comprises the
small and first expanded integer chains and their continuations,
twelve targeted terminal controls, twelve symbolic flank certificates,
and one complete finite arithmetic-period scan. The owner's 16,232
small-base controls are not rerun. The general all-flank insertion lemma
is assessed by the carry-reset argument in Section 2; the symbolic
identities provide an additional direct all-$`E`$ proof for the explicit
family used in the theorem.
