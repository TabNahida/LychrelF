# Independent review of the base-2906 family and bounded SMT encoding

**English** · [简体中文](base2906-independent-review.zh-CN.md) · [Topic index](topics.md)

## 1. Verdict and review boundary

The ordinary base-2906 family is valid for **every integer $k\ge1$**.
The width-15 core is independently certified as shortest for the stated
four-half-step return equation. The variable-base integer and bit-vector
encodings correctly express that finite-width equation, including its
fixed-width zero digits and intermediate domain bounds.

One minor validator defect was found and repaired during this review:
the positive-model helper originally did not enforce `fixed_base` or bind
all normalized metadata to the query specification. The owner added both
checks and regression tests. The current review rejects the corruption
that previously passed. The recorded discovery used `fixed_base=None`,
so the defect did not invalidate its positive witness or family proof.
No unresolved mathematical defect was found.

The result is new to this repository. This review does not establish
literature novelty, global seed minimality, any base-ten Lychrel claim,
or a complete classification of bases above 2000.

## 2. Independent reconstruction of the all-parameter word proof

The review script reads the stored digit arrays, validates every digit,
and treats them as literal words. It does not call the shell constructor
or the general polynomial-orbit engine to reconstruct their algebra.

Let $b=2906$, $M=b-1$, $a=1862$, $C=b^{a-1}$ and $D=b^a$.
The stored outer words have lengths

```math
|U|=|P|=|Q|=a,\qquad |V|=a-1.
```

Writing their values as $u,p,t,v$, the review independently checks

```math
p=D+C-1-u,\quad (p-u-1)/b\in\{0,\ldots,C-1\},
```
```math
v=R_{a-1}((p-u-1)/b),\quad t=v+R_a(u),
```
```math
p=u+1+bR_{a-1}(v),\quad p+R_a(t)+1=b(u+1),
```
```math
R_a(p)+R_a(u)=D.
```

The scalar construction of $U$ has 1860 distinct states, from 1452 to
its first occurrence of 5810. Direct modular exponentiation confirms
order 2530 for $-2$ modulo 5819, logarithm 668 for 3, and the absence
of $-1$ from that subgroup. These agree with the established outer
criterion's minimum prefix width $2530-668=1862$. Minimum prefix width
within this outer criterion is not minimum numeral width across all
possible constructions.

For the core words $W,Z,F,Y,G$, the review checks lengths
$15,16,16,17,17$, checks $G=MW0$, and evaluates all four original integer
half-steps directly. Each result lies inside its specified width. This
also verifies the positive model without relying on SMT carries or a
normalization operation.

For the all-$`k`$ step, put $q=b^k$. The review builds sparse polynomials by
literal concatenation. A fixed word of width $r$ and value $s$ has scale
$b^r$ and value $s$. A repeated digit $d$ with run length $k+o$, where
$`o\in\{0,-1\}`$, has scale and value

```math
b^{k+o}=b^o q,\qquad
\frac{d}{b-1}(b^o q-1).\qquad\text{(1)}
```

Appending a block changes a current polynomial $P$ to
$P\cdot\mathrm{scale}+\mathrm{value}$. Reversal reverses the block
order and each fixed block; constant-digit runs stay unchanged. This
reconstructs all eight value/reversal polynomials directly from

```math
UM^kW0^kV,\quad P0^{k-1}ZM^{k-1}Q,
```
```math
UM^kF0^kV,\quad P0^{k-1}YM^{k-1}Q.
```

The resulting coefficients agree with the artifact and satisfy all four
addition identities exactly. The final target is the first polynomial
with $q$ replaced by $bq$, which is precisely $A_{k+1}$.
This is polynomial identity verification using the geometric-run formula
(1); it is not interpolation through finitely many sample parameters.

Every run in these literal words has nonnegative length for $k\ge1$.
The fixed first digits are 1 or 2905, so every word is canonical.
Its endpoint pair is respectively $(1,2903)$ or $(2905,2904)$, making
every phase nonpalindromic for every parameter. Thus the ordinary
reverse-and-add identities iterate indefinitely, with no gap between
the proven word domain and the starting seed.

The width calculation is
$`2a-1+|W|+2k=3738+2k`$. The first seed has 3740 base-2906 digits and its
stored decimal encoding has 12950 digits. The polynomial engine's
sufficient threshold 1878 is correctly kept separate from the literal
word proof's stronger threshold 1.

## 3. What the minimum-width search does and does not prove

The independent breadth-first audit starts from the separate initial
oracle that enumerates all 256 exterior carry assignments for every
possible boundary digit. It finds four initial states. The transitions
are rebuilt using the older independent 256-next-carry oracle, rather
than the production four-successor recurrence.

At folded depth $d$, an odd accepted center gives width $2d+1$ and an
even accepted edge gives width $2d+2$. The queue processes states in
nondecreasing depth. A shorter occurrence of a state dominates any
later occurrence for this minimum-width question, because its center
conditions and outgoing edges depend only on that state.

Once width 15 is found, every state at depth at most seven is processed;
the first unprocessed depth has no possible width below 15. The rebuilt
prefix contains 232 processed states and 306 edges, discovers 306 states,
and has exactly the recorded graph digest. It confirms both the accepted
word and absence of a shorter accepted core.

The remaining discovered states are not all processed. The artifact
therefore correctly records `complete_reachable_graph=false`. This is
a complete shortest-core argument for one base and one return equation,
not a complete reachable graph, an all-width rejection, a count of all
cores, or a global shortest ordinary Lychrel seed.

## 4. Exactness of the SMT column equations

For a raw half-step, the constant $b-1-b^n$ changes only the low and
high boundary columns. Starting with zero low carry, the column sums are

```math
x_0+b-1,\quad x_i+x_{n-i}+c_i\ (1\le i<n),\quad x_0+c_n-1.
```

Moving the two subtractions to the opposite sides gives exactly the
equations emitted by `core_problem`. The middle sums are at most
$2b-1$, so binary carries suffice. The last digit equation, together
with its digit domain, rejects a negative top column and requires zero
final carry. Thus both lower and upper intermediate-width constraints
are enforced. Leading zeros inside fixed-width core words remain legal.

For an incremented half-step, ordinary addition starts with carry one
and ends with carry zero. The emitted equations are precisely its
digit columns. The four target lengths are correct, and the final
least-first word `[0]+W+[b-1]` is exactly the required most-first word
`(b-1) W 0`. Hence every satisfying assignment yields the original four
integer equations, and every valid bounded core supplies the encoded
digits and binary carries. No independent center constraint is missing:
the explicit whole-word equations already identify every reflected digit.

The base congruence and strict analytic width bound are necessary
restrictions for this particular architecture. They are not asserted
for arbitrary Lychrel constructions. The emitted integer formula uses
Boolean carries and `ite(carry,base,0)`, so its arithmetic is piecewise
linear; it does not multiply two unrestricted integer variables.

For bit vectors, let $B_n$ be the strict base bound and let
$s=\mathrm{bitlength}(B_n)+2$. Every valid base is below $B_n$,
every digit is below the base, and each side of a column equation is
at most $2b$. Therefore all sums are strictly below $2^s$. The sole
subtraction `base-1` is nonnegative because $b\ge2$; unsigned domain
constraints are used consistently. The finite bit-vector equations
therefore have their intended integer meaning, with no wraparound.
Excluded bases outside the actual interval are omitted before their
constants are encoded, preventing aliases modulo $2^s$.

As an additional implementation check, complete direct enumeration of
cores at bases 2, 6 and 26 and widths 1, 2 and 3 agrees with both the
integer and bit-vector solver encodings: eighteen controls pass.
These small checks supplement the general column and no-wrap arguments;
they are not the justification for unbounded-width claims.

## 5. Metadata defect, repair, and source bindings

The initial positive-model helper checked the base interval, congruence,
excluded bases and integer half-steps, but did not check `fixed_base`.
A copy of the saved valid base-2906 model with only `fixed_base=26`
was still accepted. The top-level validator also compared only the
reconstructed maximum base against the row, leaving the other normalized
query fields unchecked.

The owner repaired both issues. `validate_metadata` now reconstructs the
query and compares width, minimum and maximum bases, exclusions, fixed
base, arithmetic kind, timeout, strict bound and bit width. A stored
formula and digest are also checked when present. `validate_model`
explicitly requires the model's base to equal a requested fixed base.
The new regression test rejects both an isolated metadata change and a
coordinated fixed-base change in the row and specification.

The independent review additionally compares all normalized fields for
the eight actual exploration rows and checks their reconstructed formula
texts and hashes against the saved query archive. All eight agree.
All 28 declared source bindings across the search, family, exploration
and validation artifacts match current bytes at the reviewed checkpoint.

Seven exploration results are `unknown`; none is used as an exclusion.
The sole positive model is checked using unrestricted integer arithmetic
and then replaced by the explicit word proof. Reproducing the optional
solver's discovery timing is unnecessary for the mathematical result.

## 6. Reproduction and final limitations

```bash
python3 scripts/review_base2906_independent.py
python3 -m unittest tests.test_base2906_smt_family
```

The review script writes
[its exact report](../results/base2906_independent_review.json) and binds
the reviewed source files. Its eighteen small encoding controls use the
optional system libz3 backend. The ordinary family proof and the positive
integer witness do not depend on trusting any solver result.

The reviewed conclusions are the explicit base-2906 infinite family,
the minimum width of this specific core equation, and the exactness of
the bounded search encoding. The review leaves the repository's stated
limitations intact: no global seed minimality, no complete base interval
above 2000, no assertion that infinitely many bases accept this
architecture, no literature novelty claim, and no decimal Lychrel proof.
