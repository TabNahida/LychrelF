# Exact polynomial orbits with any number of growing blocks

**English** · [简体中文](multi-front-coefficient-orbits.zh-CN.md) · [Topic index](topics.md)

The [quadratic coefficient method](coefficient-orbit-method.md) extends to
every positive degree. This removes the two-growing-front restriction for
polynomials with supported coefficients. Every reversal is derived exactly;
no digit samples or fitted words propose an edge. A completed scaled return
proves a whole family on one fixed parameter domain.

The implementation is
[`lychrelf/polynomial_orbits.py`](../lychrelf/polynomial_orbits.py).
A first three-front/four-front experiment checks 7,814 distinct polynomials
in nine bases. Six certify, all as predecessors of known power-of-two
families after exact tail comparison. The other outcomes remain explicitly
bounded. No new recurrent mechanism or mathematical novelty is claimed.

The [periodic-word extension](periodic-polynomial-orbits.md) additionally
handles arbitrary fixed repeated words through rational low-first carries
and exact base-digit reversal. Its common-domain proof does not assume
that the constant-drift obstruction here extends to those coefficients.

## 1. Arbitrary-degree block decomposition

Let

```math
P(q)=\sum_{i=0}^{d}a_iq^i,\qquad q=b^k,\quad d\ge1,
```

initially with integral coefficients and a_d>0. Work from low powers upward,
starting with e_0=0, and define

```math
D_i=a_i-e_i,\qquad e_{i+1}=[D_i<0],\qquad 0\le i<d.
```

Put H=a_d-e_d. When

```math
H\ge1,\qquad q>\max_{0\le i<d}|D_i|,
```

each block L_i=D_i+e_{i+1}q lies between zero and q-1, and

```math
P(q)=Hq^d+\sum_{i=0}^{d-1}L_iq^i. \qquad\text{(1)}
```

To check (1), expand the blocks. At each internal power i, the positive
borrow e_i*q^i from the preceding block cancels the subtraction inside
D_i. At the highest power, e_d cancels the subtraction defining H.
Thus this is a canonical positive high block followed by d blocks of
exactly k digits, including leading zeros in each low block.

The borrow bits do not require a search: they are determined recursively
by the signed coefficients. No bound depends on an indefinitely advancing
iteration; each derived phase records a concrete lower bound, and a
successful finite cycle uses their common maximum.

## 2. Reversing a signed low block

Define

```math
\rho_b(x)=\frac{R_b(x)}{b^{\mathrm{len}_b(x)}},\qquad
\rho_b(0)=0,
```

for nonnegative integers, and

```math
\sigma_b(x)=
\begin{cases}
\rho_b(x),&x\ge0,\\
1-\rho_b(-x-1),&x<0.
\end{cases}
```

If D>=0 and q>D, padding its representation to width k gives

```math
R_{b,k}(D)=q\sigma_b(D).
```

If D<0, write q+D=(q-1)-(-D-1). The k digits are the digitwise complement
of the padded digits of -D-1. Reversing the complement therefore gives

```math
R_{b,k}(q+D)=q-1-R_{b,k}(-D-1)=q\sigma_b(D)-1.
```

Combining the cases,

```math
R_{b,k}(L_i)=q\sigma_b(D_i)-e_{i+1}. \qquad\text{(2)}
```

This proof includes D=-1 and zero blocks; numerical reversal discarding
leading zeros does not change the value of the fixed-width reversed word.

## 3. The general reversal formula

Let h be the base-b digit length of H. Reversing (1) reverses the order
of the blocks, their internal digits, and the high block. Hence

```math
R_b(P(q))=
 b^h\sum_{i=0}^{d-1}
       \bigl(q\sigma_b(D_i)-e_{i+1}\bigr)q^{d-1-i}+R_b(H).
```

Collecting equal powers yields the explicit coefficient vector:

```math
\boxed{
\begin{aligned}
r_d&=b^h\sigma_b(D_0),\\
r_{d-i}&=b^h\bigl(\sigma_b(D_i)-e_i\bigr),&&1\le i<d,\\
r_0&=R_b(H)-b^he_d.
\end{aligned}} \qquad\text{(3)}
```

The successor coefficients are a_i+r_i. Formula (3) specializes exactly
to the earlier quadratic formula. It also shows that reversal has degree
at most d and nonnegative leading coefficient. Consequently the successor
still has degree d and positive leading coefficient; a growing recurrence
can be sought within one fixed coefficient-vector length.

For example, take P(q)=2q^3-q^2-q-1. Its adjusted low coefficients are
(-1,-2,-2), all three outgoing borrow bits are one, and H=1. Formula (3)
gives

```math
R_b(P(q))=bq^3-q^2-q+1-b,\qquad q>2.
```

In base ten at q=10, this is the ordinary equality R(1889)=9881.
The identity holds for every base and parameter in the displayed domain,
not merely at that example.

## 4. Rational coefficients and one common origin

The public API accepts exact rational nonconstant coefficients whose
denominators divide powers of b. The constant coefficient must be integral.
Let E_i be the least exponent such that the denominator of a_i divides
b^(E_i). Substitution q=b^s Q clears every nonconstant denominator when

```math
s\ge\max_{1\le i\le d}\left\lceil\frac{E_i}{i}\right\rceil.
```

If H is still zero, one extra shift raises the positive integral leading
coefficient from one to at least b^d and repairs the high block. Coefficients
are never rounded. Rational coefficients produced by (3) again have
base-power denominators, so this supported class is closed under the
transition formula and normalization.

Every origin change rescales **all** previously saved phases and reversals:

```math
a_i\longmapsto b^{si}a_i.
```

A local derivation made at origin S_j with lower parameter bound K_j
translates at final origin S to

```math
k\ge\max(0,K_j-(S-S_j)).
```

The final report keeps the unchanged local derivations, every origin event,
and all coefficients in the final common variable Q=b^k. The common bound
also includes the caller's original `min_k` and the palindrome exclusions.
Unsupported denominators, such as 1/3 in base ten, are rejected. This
restriction excludes some nonextreme-digit and repeated-word families;
it is not an impossibility theorem about those families.

## 5. Infinite induction and nonpalindromicity

For each phase form the exact polynomial difference P-R_b(P). An identically
zero difference stops exploration with an identically palindromic phase.
For a nonzero difference with leading coefficient c_l, the strict Cauchy
bound

```math
Q>1+\max_{i<l}|c_i/c_l|
```

excludes every real or complex root. A nonzero constant needs no root
bound. These finite exclusions are combined with all reversal domains.

A return from a later phase to an earlier phase s is accepted only if
some positive integer g satisfies, for **every** coefficient,

```math
a_i^{\mathrm{return}}=b^{gi}a_i^{(s)},\qquad0\le i\le d. \qquad\text{(4)}
```

The leading ratio determines a candidate g only when it is an exact
base power with exponent divisible by d. Every other coefficient,
including the constant, is then compared exactly. A match of only a few
boundary coefficients is insufficient.

Equation (4) is P_return(Q)=P_s(b^gQ). Since g>0, the same common lower
parameter bound holds on every following cycle. All phases and any finite
symbolic prefix avoid palindromes on that domain. Induction proves the
entire starting polynomial family above the reported original bound.
An unclosed finite path remains `no_return_within_limit`.

Example API:

```python
from lychrelf.polynomial_orbits import reverse_polynomial, explore_polynomial_orbit

reversal = reverse_polynomial(10, (2, -1, -1, -1))
assert reversal["reverse_coefficients"] == ["10", "-1", "-1", "-9"]

# A known binary family sampled through q -> q^2.
family = explore_polynomial_orbit(2, (24, 0, -6, 0, 0), max_steps=8)
assert family["status"] == "verified_polynomial_family"
assert family["period"] == 8
```

That period eight is two passes around a known four-step cycle. Degree
and period alone do not identify a new dynamical mechanism.

## 6. First experiment with three and four growing runs

The search starts from

```math
U\,d_0^k\,c_0\,d_1^k\cdots c_{r-2}\,d_{r-1}^k\,Z,
```

where r is three or four, the d_i alternate between zero and b-1 in
either order, U is `1` or `10`, and Z is empty, `0`, or `1`. Each gap
c_i ranges over the distinct digits in {0,1,b-2,b-1}. Each initial word
becomes an integer polynomial by exact concatenation: a growing zero run
multiplies by q; a growing maximum-digit run multiplies by q and adds q-1.
Fixed digits multiply by b and add that digit. Adjacent equal word runs
are permitted; the polynomial remains exact.

The original domain starts at k>=2. The coefficient proof may increase
its fixed common bound. Exact duplicate polynomials are removed. The
experiment uses bases 2, 4, 6, 10, 14, 20, 24, 26, and 36, with at most
24 derived transitions for each distinct polynomial:

```bash
python3 scripts/probe_multifront_polynomials.py
python3 scripts/classify_polynomial_results.py
```

There are 7,824 raw proposals and 7,814 distinct polynomials. The search
completed in about five seconds on the available CPU; no GPU was used.

| Base | Distinct polynomials | Certified | Palindromic on the reported domain | Unclosed after 24 steps |
| --- | ---: | ---: | ---: | ---: |
| 2 | 142 | 5 | 54 | 83 |
| 4 | 959 | 1 | 286 | 672 |
| 6 | 959 | 0 | 260 | 699 |
| 10 | 959 | 0 | 289 | 670 |
| 14 | 959 | 0 | 277 | 682 |
| 20 | 959 | 0 | 276 | 683 |
| 24 | 959 | 0 | 249 | 710 |
| 26 | 959 | 0 | 268 | 691 |
| 36 | 959 | 0 | 277 | 682 |
| Total | 7,814 | 6 | 2,236 | 5,572 |

All six certificates start with quartic polynomials, and each has minimum
original parameter seven. All five binary inputs enter a period-eight
cycle after two steps; the base-four input enters a period-twelve cycle
after three steps. Full reports and representative bounded traces are in
[the search artifact](../results/multifront_polynomial_probe.json).
The bounded statuses cannot exclude another return, a smaller starting
parameter, longer fixed words, unequal run slopes, or another arrangement.

## 7. A quartic prefix can collapse to a quadratic mechanism

The first binary input is

```math
P_0(q)=16q^4+8q^3-4q^2+4q-2.
```

Its first two exact additions give

```math
\begin{aligned}
R_2(P_0)&=16q^4-8q^3+8q^2-4q+1,\\
P_1&=32q^4+4q^2-1,\\
R_2(P_1)&=64q^4-16q^2+1,\\
P_2&=96q^4-12q^2.
\end{aligned}
```

Thus P_2(q)=24Q^2-6Q with Q=2q^2, exactly the previously known binary
power-of-two family. The odd powers cancel in the first addition; the
remaining constant cancels in the second. The initial exponent support
has gcd one, so inspecting only the starting polynomial would miss the
subsequent reduction to a resampled quadratic cycle.

The comparison script re-derives every candidate and reference certificate,
then checks all cycle coefficients under

```math
Q_{\mathrm{reference}}=b^t q_{\mathrm{candidate}}^s
```

with integer s>=1, integer t, phase rotation, and the exact parameter
advance on each cycle wrap. It checks the reference's parameter bound as
well as the candidate's. All six hits have s=2 and t=1 relative to a known
power-of-two cycle, with the recorded phase rotations. Their complete
identities are saved in
[the alignment artifact](../results/multifront_polynomial_alignment.json).
They are additional polynomial predecessors and parameter resamplings,
not new recurrent families.

## 8. Validation and remaining scope

Tests compare 180 signed or fractional polynomials of degrees one through
seven against independent integer reversal at three domain parameters.
The quadratic specialization is compared with the previous implementation,
including common-origin changes and symbolic prefixes. Known quartic and
sextic resamplings must traverse multiple complete cycles before closing.
Invalid denominators, finite-prefix outcomes, and palindromic phases are
checked separately.

The method is exact arithmetic with a documented induction, not a formal
proof kernel. It adds a useful dimension to discovery, but the present
short-block search finds only known tails. The promising next extensions
are richer fixed blocks, unequal growing slopes, and exact treatment of
rational denominators associated with nonextreme repeated digits or words.

## 9. An invariant sign obstruction to any future scaled return

The finite search led to an additional exact obstruction. For a supported
polynomial with positive leading coefficient A, let C be its constant
coefficient. Read all coefficients below A from high to low, including C,
and let s be the sign of the first nonzero one; take s=0 if all are zero.
The following two regions are invariant under exact reversal-addition and
all common parameter-origin changes:

```math
\mathcal C_+=\{C\ge0,\ s\ge0\},\qquad
\mathcal C_-=\{C<0,\ s<0\}.
```

In the first region C strictly increases at every step. In the second it
strictly decreases. Therefore neither region admits any eventual finite
scaled coefficient return, including a return after a symbolic prefix.
This excludes a certificate mechanism, not the existence of individual
Lychrel numbers represented by these polynomials.

### 9.1. The last borrow and the constant increment

After integral normalization, e_d equals one precisely when the highest
nonzero coefficient below A is negative. A nonzero coefficient resets the
borrow to its own sign, and higher zero coefficients propagate that bit.
In the all-zero case e_d=0. Formula (3) consequently gives

```math
C'-C=R_b(H)-b^h e_d.
```

Since H is a positive h-digit integer, its numerical reversal is between
one and b^h-1, even when H ends in zeros. Thus C increases by at least one
when e_d=0, and decreases by at least one when e_d=1. What remains to prove
is that the leading lower-coefficient sign persists.

### 9.2. The reversal preserves the appropriate lexicographic sign

In the positive region, C>=0 gives e_1=0. Scan a_1,a_2,...,a_(d-1)
from low to high. Initial zero coefficients give zero reversal coefficients
below its leading coefficient. At the first nonzero a_i, the corresponding
reversal coefficient is b^h*sigma_b(a_i)>0, whatever the sign of a_i.
If no such a_i exists, the reversed constant is R_b(H)>0. Hence the
reversal's lower coefficient vector is lexicographically positive.
Adding it to a lexicographically nonnegative vector preserves positivity,
and the constant increases while remaining nonnegative.

In the negative region, C<0 gives e_1=1. Initial a_i=0 give D_i=-1
and sigma_b(-1)-1=0, so the corresponding reversal coefficients vanish.
At the first nonzero a_i, the reversal coefficient is

```math
b^h\bigl(\sigma_b(a_i-1)-1\bigr)<0.
```

For positive a_i, sigma_b(a_i-1)<1; for negative a_i, the complement
formula also gives a strict value below one. If every a_i is zero, the
reversed constant R_b(H)-b^h is negative. Thus the reversed lower vector
is lexicographically negative. The sum of two such vectors has the same
sign, while C decreases and remains negative.

These arguments also cover degree one, where the scan is empty and the
constant alone supplies the sign. Scaling q by b^s multiplies each
nonconstant coefficient by a positive number and leaves C unchanged.
It therefore preserves both regions and their strict constant drift,
including for supported rational input coefficients after normalization.

### 9.3. Why later prefixes and origin changes cannot evade the obstruction

Inside either invariant region, distinct times have distinct constant
coefficients. Substitution q -> b^g*q does not change a constant
coefficient, so no two such phases can be related by a scaled return.
A phase outside the region cannot become identical to an inside phase by
rescaling, because the membership signs are also preserved. Once a finite
prefix enters the region, neither a later cycle nor a return across that
prefix can supply the required identity.

For extreme-digit word templates, the sign of the highest lower coefficient
records whether the first growing block is zero or maximum; C similarly
records the last growing block. Consequently equal extreme digits in the
first and last growing blocks force one of these regions. This allows
arbitrary fixed connecting words and positive integral growth slopes when
all growing blocks use extreme digits. In particular, every odd number of
alternating zero/maximum growing runs has this obstruction. All 1,575
cubic inputs of the current search lie in these regions from the start.

### 9.4. Pruning the saved experiment

The public helper `constant_drift_obstruction(base, coefficients)` reports
this theorem separately from a bounded orbit's computational outcome. Of
the 5,572 unclosed 24-step searches, 5,504 have already entered a drift
region and can never have a finite scaled return in this coefficient
model. The remaining 68 starting polynomials and their full paths are
retained for follow-up. The separate drift annotation does not convert a
finite nonpalindromic prefix into a Lychrel proof.

The [independent review](polynomial-drift-review.md) supplies a second
mathematical derivation and an exact-arithmetic checker. Its saved checks
cover 26,040 one-step polynomial reversals, 78,120 independent scalar
reversals, and 13,359 invariant-cone cases. The finite checks complement
the invariant proof, rather than replacing it.

### 9.5. Follow every remaining input through 128 transitions

The follow-up retains all 68 inputs rather than a sample of representative
traces. Each is re-derived from its original polynomial, with at most 128
transitions and the same rules for translating every phase to one common
parameter origin:

```bash
python3 scripts/followup_multifront_polynomials.py --max-steps 128
```

Another 17 inputs enter a drift region: two in base 6, three in base 10,
eleven in base 20, and one in base 36. There are no additional certified
returns or identically palindromic phases. The remaining 51 inputs consist
of 28 in base 2, nine in base 4, and two each in bases 6, 10, 14, 20, 24,
26, and 36. Their complete reports and the obstruction witnesses are in
[the follow-up artifact](../results/multifront_polynomial_followup.json).

These 51 are unresolved coefficient paths, not 51 demonstrated Lychrel
families. In particular, the common parameter bound can increase when a
finite trace is extended; indefinitely extending such traces would not
alone cover a single fixed seed. Further work should seek a recurrence or
an invariant for the surviving coefficient patterns.
