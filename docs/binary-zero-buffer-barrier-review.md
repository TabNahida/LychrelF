# Independent review of the binary zero-buffer barrier

**English** · [简体中文](binary-zero-buffer-barrier-review.zh-CN.md) · [Topic index](topics.md)

## Verdict and reviewed scope

No defect was found in the conditional theorem stated in
[the zero-buffer derivation](binary-zero-buffer-barrier.md). For every
integer buffer width `m >= 16`, its endpoint hypothesis forces the next
overflow-pair word

```math
DADADD\,A^{\lfloor(m-14)/2\rfloor},\qquad A=01,\quad D=11.
```

This review covers the all-index shadow identity, coupling for arbitrary
finite middles, precision bookkeeping, and the scope of the conclusions.
It does not supply a mechanism forcing increasingly deep buffers, exclude
the remaining normalized language, or establish a Lychrel number. The
empty-middle examples actually become palindromes in one addition.

The reviewed package consists of the derivation, module, producer,
validator, certificate, validation report, and tests. The
[three-cluster normal-form document](binary-three-cluster-normal-form.md)
was also read for the meaning of the gap and density consequences. Its
large graph computation is not independently repeated here. The existing
certificate binds that frozen graph artifact, and the review checks those
bindings without extending the search.

The new script imports no owner arithmetic or validation functions. It
derives the all-index word values by summing intervals of set bits, then
uses independent scalar arithmetic for selected finite controls. The
mathematical arguments below remain necessary: neither finite controls
nor this arithmetic script are a proof-assistant verification.

## Independent all-index calculation

Let `r >= 4`, `u = 2^r`, and count bit positions from zero at the least
significant end. The four words in the source document have the following
disjoint set-bit intervals. An interval with upper endpoint one below its
lower endpoint is empty, which is needed at `r = 4`.

| Word | Set-bit positions |
| --- | --- |
| P | `{0}`, `[2,r-3]`, `{r+1}`, `[2r-2,2r-1]` |
| Q | `[0,1]`, `{r-2}`, `[r+2,2r-3]`, `{2r-1}` |
| R | `{0}`, `[2,r-2]`, `{r}`, `[2r-1,2r]` |
| S | `[0,1]`, `{r}`, `[r+2,2r-2]`, `{2r}` |

For an interval `[a,b]`, its integer contribution is `2^(b+1)-2^a`.
Thus, for example,

```math
P=1+(2^{r-2}-4)+2^{r+1}
 +(2^{2r}-2^{2r-2})
 =\tfrac34u^2+\tfrac94u-3.
```

The same calculation gives

```math
Q=\tfrac34u^2-\tfrac{15}4u+3,\quad
R=\tfrac32u^2+\tfrac32u-3,\quad
S=\tfrac32u^2-3u+3.
```

Every interval length and separation is affine in `r`; checking its slope
and value at `r = 4` proves validity for all `r >= 4`. Reflecting each
position by `i -> 2r-1-i` maps the intervals for P exactly to Q. Reflection
by `i -> 2r-i` maps R exactly to S. This proves the literal reversals at
widths `2r` and `2r+1`, including the empty-run boundary.

For `Z_r = 3(2^r-1)`, the set-bit positions are `{0}`, `[2,r-1]`, and
`{r+1}`. Their terminating radial fractions give

```math
F(Z_r)=\tfrac12+(\tfrac14-2^{-r})+2^{-r-2}
       =\tfrac34-\tfrac3{2^{r+2}}=:f_r.
```

Shifting an integer left by `r-2` divides its radial fraction by
`2^(r-2)`, so `F(X_r)=2^(2-r)f_r`. The reversed-word identities then
give the four successive radial totals

```math
\tfrac34+\tfrac94t-3t^2,\quad
\tfrac32-\tfrac32t,\quad
\tfrac34+\tfrac34t-\tfrac32t^2,\quad
\tfrac32-\tfrac34t,
\qquad t=2^{-r}\in(0,1/16].
```

The two nonoverflow totals are increasing functions of `t` on this
interval. Their maxima are `225/256` and `405/512`, respectively, both
strictly below one. These are slightly sharper than the sufficient
coefficient bounds in the source. The two overflow totals have minima
`45/32` and `93/64`, both strictly above one. Finally, the integer
identities `P+Q=2X_r` and `R+S=X_(r+1)` prove

```math
U_r\xrightarrow{01}V_r\xrightarrow{01}U_{r+1}
```

for every `r >= 4`. The finite prefix reaches `U_8`, which connects this
identity to the specific shadow starting at `(6,3)`. Recalculation at
`r = 3` gives `0111`, confirming that the minimum-index condition matters.

## Arbitrary-middle coupling

The incoming carry into a high block is always either zero or one in
binary addition. Disjoint endpoint blocks of width `p` give low sum
`x+z` and high sum

```math
S+h=R_p(x)+R_p(z)+h,\qquad h\in\{0,1\}.
```

The assumptions `x,z < 2^(p-1)` make both reversed words even. Therefore
S and the threshold `2^p` are even; the two consecutive values `S,S+1`
cannot lie on different sides of that threshold. This proves equality
of actual and shadow overflows for every middle, without assuming that
an actual carry vanishes or that both carry values are realizable.

The low sum is below `2^p` and receives no carry from a more significant
column. On an overflow, the top `p` result bits encode
`floor((S+h)/2)=S/2`. On a nonoverflow, deleting the innermost high bit
gives that same quantity at width `p-1`. This removes all dependence on
h. Truncating the low block to the same width gives the claimed common
radial precision. The actual integer length never decreases and the
retained width never increases, so this reasoning stays valid even when
the original middle is empty.

The two saved failure controls are meaningful. Dropping the inner-zero
guard lets `p=2,x=2,z=1` have different overflow outcomes for the two
carries. Keeping full precision after a nonoverflow fails already at
`p=3,x=0,z=1`, whose high radial outputs can be 1 and 5. The review
reproduces both controls and separately checks selected inputs at widths
2, 3, 9, 16, and 31, including both possible incoming carries.

## Precision and the final-pair boundary

After `a` coupled nonoverflows, common precision is `m-a`. If the largest
source word has bit length b, the coupling hypothesis requires
`m >= b+1+a`. The first twelve additions have the successive requirements
`4,5,...,15` and contain two nonoverflows. The complete prefix therefore
leaves precision `m-2` at `(6120,765)`.

For ordinary-pair index `j >= 0`, both raw-step sources have maximum word
length `13+j`. The first three cases follow from the finite table. The
remaining cases alternate `U_(8+k)` and `V_(8+k)`, whose source and
intermediate lengths are `16+2k` and `17+2k`; these are exactly `13+j`.
The guards for the first and second raw step of pair j are consequently

```math
m\ge16+2j,\qquad m\ge17+2j.
```

For q ordinary pairs, fully coupling the first `q-1` pairs needs at most
`m >= 13+2q`. The first step of the last pair requires `m >= 14+2q`.
Its second step does not need full coupling: an even low digit becomes
odd after one binary reverse-and-add step, and the next step must
overflow because both exterior digits are one. It also returns the low
digit to even, so the pair alignment persists.

This is essential when m is even. At `m=16,q=1`, the first step of the
last pair has the required guard, while its second step would require
`m >= 17` if one incorrectly demanded full shadow coupling. The parity
argument closes precisely this gap. For every `m >= 16`, choosing
`q=floor((m-14)/2)` gives the stated theorem. The script records the even
and odd boundary distinction explicitly; it does not claim agreement
with the full shadow after the final compulsory overflow when its guard
is unavailable.

## Conditional consequences and palindrome control

At a normalized first-singleton start, the theorem forbids the next D
until at least q ordinary pairs have occurred. The separate normal-form
restriction gives `c >= 4`, hence `c >= max(4,q)`. The known width-eight
prefix does not imply the width-sixteen hypothesis.

Unbounded buffer depths along a subsequence force unbounded corresponding
gaps along that subsequence. They do not imply convergence of all gaps.
If instead depths tend to infinity along all sufficiently late starts,
then all `c_i` tend to infinity. There are four optional overflows per
complete segment of `6+c_i` pairs and at most four in a partial segment.
The number of completed segments divided by the elapsed number of pairs
then tends to zero. One compulsory overflow per pair, with at most one
unfinished raw step, yields length/addition ratio tending to `1/2`.
The source correctly makes these conclusions conditional.

For the empty middle,

```math
n_m=3\cdot2^{2m-2}+6,\qquad
n_m+R(n_m)=9(2^{2m-3}+1).
```

The latter word is `1001 0^(2m-7) 1001` and is a palindrome. Continued
arithmetic iteration still has the theorem's overflow prefix. This
decisive counterexample prevents a nonpalindromicity conclusion from
the buffer hypothesis alone. The review independently checks this
formula at every selected width.

The five saved finite-graph witnesses to failure of the proposed
`X = 2R_w(Y)` congruence were also checked arithmetically. Their differences
have 2-adic valuation eight. Membership and full graph counts were not
recomputed here; they remain covered by the frozen owner validator.
These finite witnesses refute that particular finite-graph invariant,
without deciding whether a stronger statement could hold along actual
infinite trajectories.

## Reproduction and artifact boundaries

Run the focused review with:

```bash
python3 scripts/review_binary_zero_buffer.py
```

The result is `results/binary_zero_buffer_review.json`. It records exact
symbolic checks, 68 incoming-carry cases, and 66 integer controls containing
1,188 additions. The integer controls use buffer widths 16, 17, 18, 19,
20, and 33; middle lengths 0, 1, 17, and 64; and distinct members of
`{0,2^k-1,floor((2^k-1)/3),floor(2(2^k-1)/3)}`. They include longer
interiors than the owner sweep, but do not establish a new universal
claim. All palindrome encounter steps in these windows are retained.

The review checks existing certificate and validation bindings, and binds
the reviewed sources plus this document and script by SHA-256. It does
not repeat the owner's full 21,844-case coupling sweep or 882-case integer
sweep, alter any owner artifact, or raise any graph-search cap. The
outcome is approval of the stated conditional theorem with its existing
limitations, leaving the mechanism of growing buffers unresolved.
