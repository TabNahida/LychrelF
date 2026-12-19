# Exact polynomial reversal for periodic digit blocks

## 1. Extension and scope

The earlier [polynomial engine](multi-front-coefficient-orbits.md) handles
integer coefficients and denominators dividing powers of the base. A
growing nonextreme digit or word usually introduces a denominator such as
b-1 or b^h-1. This note removes that restriction on a specified parameter
progression, without fitting digit samples.

Fix b>=2 and word width h>=1, and put B=b^h and q=B^k. The new engine
handles any positive-degree rational polynomial whose coefficient
denominators divide (B-1) times a power of B, provided its values are
integers on this progression after a finite origin shift. The constant
denominator must divide B-1. The leading coefficient is positive.

All reversals remain reversals of individual **base-b digits**. This is
not reversal of base-B digits: a repeated h-digit word must also be
reversed internally. Leading zeros in a repeated word remain significant.

Implementation: [periodic_polynomial_orbits.py](../lychrelf/periodic_polynomial_orbits.py).
The old engine remains unchanged. No previous sign-drift obstruction is
silently extended to the new rational domain.

## 2. Normalization and the integrality condition

Write P(q)=sum a_i q^i, with powers indexed from zero to d. Separate each
denominator into its part supported on primes dividing B and its coprime
part. The latter must divide B-1. Substitution q=B^s Q clears the supported
part of every nonconstant coefficient for a finite s. A supported factor
in the constant denominator cannot be cleared this way and is rejected.

After normalization, all denominators divide B-1. Since Q=B^k is one
modulo every such denominator,

$$
P(B^k)-P(1)\in\mathbb Z.
$$

Thus P(1) being an integer is necessary and sufficient for integrality
at every k on this normalized progression. A failed test is a rejection
of this parameter class, not an assertion that no other residue class
of exponents gives integers. For example, callers may precompose with
q -> b^u q and choose a larger word width to select another progression.

At most one further origin shift is needed to make the high block below
positive: a positive rational leading coefficient with denominator
dividing B-1 is at least 1/(B-1), and multiplying it by B^d makes it
greater than one.

## 3. Rational carries split the polynomial into exact integer blocks

Start with e_0=0. For i=0,...,d-1, define C_i=a_i-e_i and choose

$$
e_{i+1}=
\begin{cases}
\{-C_i\},&C_i\notin\mathbb Z,\\
0,&C_i\in\mathbb Z,\ C_i\ge0,\\
1,&C_i\in\mathbb Z,\ C_i<0.
\end{cases}                                                   \tag{1}
$$

Here braces denote fractional part in [0,1). In every case
C_i+e_{i+1} is an integer. Also 0<=e_{i+1}<=1, with denominator dividing
B-1. Put

$$
L_i(q)=e_{i+1}q+C_i,\qquad H=a_d-e_d.
$$

Expanding and cancelling the adjacent carries proves

$$
P(q)=Hq^d+\sum_{i=0}^{d-1}L_i(q)q^i.                         \tag{2}
$$

The high block H is integral: iterating (1) gives
e_d=-sum_{i<d}a_i modulo one, so H=P(1) modulo one. Normalization
ensures H>=1.

For sufficiently large q, every L_i is an integer in [0,q).
For 0<e_{i+1}<1 this follows from its slope. If e_{i+1}=0 then
C_i>=0; if e_{i+1}=1 then C_i is an integer at most -1. These two
boundary cases also eventually lie in the required interval. Therefore
(2) is a canonical high block followed by d blocks of exactly hk
base-b digits. Zero and maximum blocks are included.

## 4. Exact reversal of one periodic block

Consider L(q)=lambda*q+C with lambda from (1). Define

$$
t=(B-1)\lambda,\qquad m=\lambda+C\in\mathbb Z.
$$

The integer t lies between zero and B-1 and is an h-digit base-b word,
padded with leading zeros when necessary. Then

$$
L(B^k)=t\frac{B^k-1}{B-1}+m.                               \tag{3}
$$

Choose the least r>=0 such that

$$
0\le X_r=\lambda B^r+C<B^r.                                \tag{4}
$$

This X_r is integral. For every k>=r, equation (3) has the fixed-width
digit decomposition

$$
L(B^k)=[t]^{k-r}[X_r]_{hr}.                               \tag{5}
$$

The right side concatenates k-r copies of the h-digit word t and an
hr-digit tail X_r. Equation (4) verifies the tail; the recurrence
X_{r+1}=t B^r+X_r proves validity for every larger k. A zero-width tail
is permitted when r=0.

Let t*=R_{b,h}(t) and x*=R_{b,hr}(X_r), using fixed-width reversals.
Reversing the word in (5) gives

$$
R_{b,hk}(L(B^k))
=x^* B^{k-r}+t^*\frac{B^{k-r}-1}{B-1}
=\alpha q+\beta,                                          \tag{6}
$$

where

$$
\boxed{\alpha=\frac{x^*+t^*/(B-1)}{B^r},\qquad
       \beta=-\frac{t^*}{B-1}.}                            \tag{7}
$$

This single formula includes lambda=0 and lambda=1, negative finite
perturbations, zero tails, and words beginning with zeros. There is no
extrapolation from a finite list of parameter values.

## 5. Assemble the reversed polynomial

Let H have u canonical base-b digits, and let R_b(H) be its reversal.
For the low-first blocks in (2), obtain (alpha_i,beta_i) from (7).
Reversing the block order gives

$$
R_b(P(q))
=b^u\sum_{i=0}^{d-1}(\alpha_iq+\beta_i)q^{d-1-i}+R_b(H).
$$

Consequently the reversed coefficients, in decreasing power order, are

$$
\begin{aligned}
r_d&=b^u\alpha_0,\\
r_{d-i}&=b^u(\alpha_i+\beta_{i-1}),\quad1\le i<d,\\
r_0&=b^u\beta_{d-1}+R_b(H).                                \tag{8}
\end{aligned}
$$

The common local domain is k>=max r_i. Every coefficient denominator
in (8) again divides (B-1) times a power of B, and the constant
denominator divides B-1. The class is closed under reversal-addition
and further finite origin shifts. Integrality after such a shift follows
both from the digit identity and from Section 2.

For example, in base ten with h=2,

$$
P(q)=q^2+\frac{12}{99}(q-1),\qquad q=100^k
$$

has low block consisting of k copies of 12 and a zero block above it.
Its exact reversal is

$$
R_{10}(P(q))=\frac{210}{99}(q^2-q)+1.
$$

The numerator 21 comes from reversing the two-digit word 12. Reversing
base-100 digits instead would incorrectly retain 12. For the word 01,
the fixed-width reversal is 10, which is also handled by (7).

## 6. Infinite certificates use one common parameter domain

At each step the engine derives (8) and adds its coefficients to those
of P. Every origin change rescales all earlier phases and reversals:
a_i becomes B^(si)*a_i. Earlier local parameter bounds are translated
to the final common variable Q=B^k. Their maximum is a single fixed
bound for every phase.

For each phase the polynomial difference P-R_b(P) is checked. An
identically zero difference stops with an identically palindromic phase
on its reversal domain. Otherwise a strict Cauchy root bound gives a
finite parameter bound above which that phase is never palindromic.

A return is accepted only when every coefficient, including the constant,
satisfies P_return(Q)=P_start(B^g Q) for the same positive integer g.
Combining this identity with the fixed common domain proves every
subsequent cycle by induction. The symbolic preperiod is checked too.
A finite unclosed path remains unresolved, even if every displayed phase
avoids palindromes. Extending it can increase the required parameter
bound and need not establish an infinite future for one fixed seed.

The returned growth g counts blocks of h digits in the parameter, not
individual base-b digits. This distinction matters when comparing a
period obtained at h=2 with the same family sampled at h=1.

## 7. First reproducible search

The first experiment checks templates

$$
u\,U^k\,v\,V^k\,z,
$$

in bases 3,4,6,10,14, with both repeated words of width h=1 or h=2.
The leading digit u is 1 or b-1, the middle digit v is in the distinct
set {0,1,b-2,b-1}, and the trailing digit z is zero or one.

For h=1 every repeated digit is considered. For h=2 the word values
are the distinct set {0,1,b,b+1,B-2,B-1}, retaining leading zeros.
Cases where both words are extreme are omitted because the earlier
engine already supports them. Duplicate coefficient vectors are removed.
Each unique polynomial receives at most 32 exact transitions.

Writing alpha=U/(B-1), gamma=V/(B-1), direct concatenation gives

$$
P(q)=b^2(u+\alpha)q^2
+b(v-b\alpha+\gamma)q+z-b\gamma.                            \tag{9}
$$

This is the input construction, rather than an interpolation from words.

The search covers 7,804 unique templates and independently compares
114,933 derived phase reversals with scalar base-b arithmetic at their
final common parameter bounds. Four certify, all in base four.
Each enters **exactly** the polynomial

$$
A(q)=320q^2-20q
$$

after two steps. This is the previously proved
[power-of-two family](power-of-two-family.md), with no coefficient
approximation or partial-tail match. Thus these are certified predecessors
of a known mechanism, not new recurrent families.

The two h=1 inputs have fixed digits (u,v,z)=(3,3,0) and ordered repeated
digits (1,2) or (2,1). They have a six-step eventual coefficient period
and sufficient original parameter k>=5. The two h=2 inputs use word
values (4,14) or (14,4), namely (10,32) or (32,10) in base four.
They have a twelve-step sampled period and sufficient k>=3.
The doubled period reflects the parameter stride q=16^k.

The later [periodic interior theorem](periodic-bulk-dynamics.md) proves
that two growing words of digit periods dividing two cannot remain
nonconstant in a positive-growth recurrent family. It explains this
search outcome structurally and motivates three-digit interiors.

No new cycle was found in the other tested bases. Finite unclosed cases
are not excluded beyond 32 steps, and the stated domain bounds are
sufficient rather than minimal.

The [search artifact](../results/periodic_polynomial_probe.json) retains
every input and outcome, all four complete certificates, their origin
changes and block derivations, and the exact known-tail identities.

The [independent audit](../results/periodic_polynomial_validation.json)
checks all four scaled coefficient returns, 132 scalar phase reversals
at three parameters, and exact seed entries followed through two cycles.
Its four certified base-four seeds, written in decimal, are 55933608,
61519188, 876936120, and 1055838480. The audit imports no polynomial
generator. The universal parameter claims rely on Sections 2--6 and
the previously proved target family, not on the finite replay alone.

## 8. Reproduction and checks

The focused tests independently compare rational polynomials of degrees
one through four in bases two through ten and word widths one through
three with scalar reversal at three successive valid parameters.
Additional checks cover supported denominator clearing, rejected residue
classes, the old integral-polynomial specialization, the independent
one-run coefficient specialization, nonsymmetric words, zero-padded
words, a known infinite cycle, and explicit finite-prefix statuses.

A separate [supported-denominator review](../results/periodic_polynomial_supported_denominator_review.json)
deliberately applies inverse parameter-origin shifts to 54 rational inputs
in bases 6,10,12, word widths one through three, and degrees one, two,
four. It verifies 162 reversals at their certified boundaries and 322
phase reversals on translated common domains. The
[review script](../scripts/review_periodic_supported_denominators.py)
records the deterministic inputs and scope; these are implementation
checks, separate from the universal reversal derivation above.

```bash
python3 scripts/probe_periodic_polynomials.py
python3 scripts/validate_periodic_polynomials.py
python3 -m unittest discover -s tests -p 'test_periodic_polynomial_orbits.py' -v
```
