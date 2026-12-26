# Uniform joint-prime obstructions from a norm-one torus

**English** · [简体中文](joint-torus-annihilators.zh-CN.md) · [Topic index](topics.md)

## 1. Result, provenance, and scope

This package continues the joint core insertion equation
`C[n,m]*B+D[n,m]=0`. It proves sixteen prime obstructions that hold for
**every nonnegative n,m**, and excludes all eight complete offset lines
`(n,m)=(k,k+h)` and `(k+h,k)` for h=13,14,15,16 and every k>=0.

The main new step is to reduce a common zero of C,D modulo a prime to
at most four algebraic pairs, then test necessary generator power
identities. Large prime factors can be rejected with logarithmic modular
exponentiation. Neither a long recurrence orbit nor a discrete logarithm
is required for this step.

The determinant and norm reduction themselves were already proved in
[joint-core-insertions.md](joint-core-insertions.md), Section 3. The present
argument normalizes that reduction to a fixed line on a conic and adds
joint generator-annihilator certificates. The sharp offset divisor bound
and exact five-adic cap come from
[joint-five-adic-centers.md](joint-five-adic-centers.md). We do not claim
these inherited facts as new discoveries.

Combined with the frozen exclusions through h=12, any additional
accepting pair in this particular construction must satisfy

```math
n,m\ge3,\qquad |n-m|\ge17,\qquad
n\equiv0\text{ or }2\pmod3,\qquad B\equiv n\pmod3.
```

These are necessary conditions only. The known zero-insertion pair
`(n,m,B)=(0,0,52866)` remains separate. This result neither classifies
the remaining quadrant nor proves a new ordinary Lychrel family.

## 2. Normalize the two independent indices

Write

```math
M=\begin{pmatrix}-7&1\\-16&0\end{pmatrix},\qquad R=M/4,
\qquad Q(a,b)=16a^2-7ab+b^2.
```

The characteristic identity `M^2+7M+16I=0` gives a two-coordinate
algebra: the pair (a,b) represents `aM+bI`, and

```math
(a,b)(c,d)=(-7ac+ad+bc,\ bd-16ac).\qquad\text{(1)}
```

Its determinant is Q(a,b). For any odd prime p, write

```math
R^n=uM+vI,\qquad R^m=xM+yI.
```

Since det(R)=1, both Q(u,v)=1 and Q(x,y)=1 in the field F_p.
Normalizing C and E=(D-4C)/5 by the unit `4^(n+m)` gives

```math
c=x c_1(u,v)+y c_0(u,v),\qquad
e=x e_1(u,v)+y e_0(u,v),\qquad\text{(2)}
```

where the frozen forms are

| Form | Constant | u | v |
| --- | ---: | ---: | ---: |
| c0 | 27392 | -23939 | -27403 |
| c1 | 123648 | 606021 | -23939 |
| e0 | 89344 | -54806 | 26970 |
| e1 | -449280 | -47878 | -54806 |

For p!=5, a common zero of C,D is exactly a common zero of c,e. Five
is handled separately by the inherited all-depth theorem.

## 3. The old determinant becomes a two-point intersection

Because Q(x,y)=1, the vector (x,y) is nonzero. Equation (2) therefore
requires `c0*e1-c1*e0=0`. The exact homogeneous coefficient vector in the
order `s^2,s*u,s*v,u^2,u*v,v^2` is

```text
[-23353884672, -37923848192, 9614393344,
 34359738368, -15032385536, 2147483648]
= 2^20 * [-22272, -36167, 9169, 32768, -14336, 2048].
```

The last three entries are `2048*Q(u,v)`. Setting s=1 and Q=1
reduces the determinant to the line

```math
9169v-36167u-20224=0.\qquad\text{(3)}
```

This is exactly the normalized old invariant `w_n/5`; no new
determinant identity is being inferred from sampled values.

When 9169 is invertible, substitute

```math
v=(20224+36167u)/9169
```

into Q(u,v)=1. After multiplication by 9169^2, the resulting polynomial
is exactly three times

```math
P(u)=110624768u^2+54948608u+108313205.\qquad\text{(4)}
```

Its discriminant is

```math
\mathrm{disc}(P)=-8151\,(2347264)^2.\qquad\text{(5)}
```

Here 9169=53*173 and 110624768=2^19*211. In each of the twenty-five
prime certificates below, 2,3,5,9169,110624768 and the discriminant are
units. The discriminant is a nonzero square, so the complete set of
n-coordinates consists of exactly two points:

```math
u={-54948608\pm2347264\sqrt{-8151}\over221249536},\qquad
v={20224+36167u\over9169}.\qquad\text{(6)}
```

This is an algebraic completeness argument, not a scan over n. A
nonsquare discriminant would immediately exclude a prime, but none of
the twenty-five selected primes is eliminated that way. Primes at which
a denominator or discriminant vanishes are outside this certificate
class and require separate treatment.

## 4. Exhaust the m-coordinates without enumerating m

At each of the two points, the producer and validator explicitly check
that `(c0,c1)!=(0,0)`. Thus the complete kernel of the C equation is

```math
(x,y)=t(c_0,-c_1).
```

Set

```math
A=Q(c_0,-c_1)=16c_0^2+7c_0c_1+c_1^2.
```

The condition Q(x,y)=1 is `t^2*A=1`. It has no solution if A is zero
or a nonsquare. If A is a nonzero square, the only two solutions are

```math
(x,y)=\pm(c_0,-c_1)/\sqrt A.\qquad\text{(7)}
```

The E equation follows from the determinant; both implementations also
check it explicitly. Consequently there are at most four algebraic
joint pairs. A degenerate zero C row must not be treated as having no
solutions: it would require a separate kernel calculation. No selected
prime has that degeneracy.

## 5. The uniform annihilator theorem

Suppose L>0 and `R^L=I mod p`. Every actual coordinate `R^n` obeys
`(R^n)^L=I`; the same holds for m. Hence:

> If every pair in the complete algebraic list fails at least one of
> these two power identities, p never divides both C[n,m] and D[n,m],
> for any nonnegative n,m.

In particular, an integer center requires C|D, so such a p can never
divide C at any integer center. **Every power of p** may therefore be
removed from every offset divisor bound, independently of h.

For discovery, let chi be the Legendre symbol of -15. The norm-one
group of the separable quadratic algebra has order `N=p-chi`: it is
isomorphic to F_p^* in the split case and is the norm kernel in
F_(p^2)^* otherwise. The scripts do not need to trust a computed group
order: they directly verify `R^N=I`, and every final `R^L=I`.

Starting from N, try primes q<500 in increasing order and replace L
by L/q whenever q divides L and the direct power test still gives I.
The successful reduction chain and every candidate's final Lth power
are saved. Failed trial reductions are deterministically replayed by
the independent validator. No minimality of L is asserted. A surviving
algebraic pair means only that this necessary test is inconclusive.

| p | Certified annihilator L | Uniformly forbidden |
| ---: | ---: | :---: |
| 47 | 23 | yes |
| 73 | 37 | yes |
| 131 | 66 | yes |
| 157 | 79 | no |
| 541 | 270 | no |
| 4001 | 2001 | yes |
| 19801 | 4950 | yes |
| 37691 | 6282 | no |
| 97879 | 48939 | no |
| 98429 | 49215 | no |
| 119173 | 59587 | no |
| 2189491 | 1094745 | yes |
| 5662637 | 28891 | yes |
| 13512539 | 2252090 | yes |
| 32938729 | 8234682 | yes |
| 315540937 | 157770469 | no |
| 531696251 | 88616042 | yes |
| 579336827 | 289668413 | no |
| 837531649 | 26172864 | yes |
| 9595255099 | 1599209183 | yes |
| 25481701409 | 12740850705 | no |
| 1353455767949 | 225575961325 | yes |
| 6749136113911 | 224971203797 | yes |
| 1079344395173203 | 269836098793301 | yes |
| 25438889027225711 | 6359722256806428 | yes |

For example, p=5662637 has `N/L=196`; both possible n points fail.
For p=837531649, `N/L=32`, and both n points again fail. At
p=32938729, an n point passes but its m candidates fail. The large
55-bit factor is handled by the same finite algebraic procedure.

## 6. Intermediate filters and their limits

The matrix `S=(M+4I)/2` has determinant one and S^2=R. Therefore
every actual R^n is a square in the norm-one group. For any norm-one
matrix T, `trace(T^2)+2=trace(T)^2`, so a necessary condition on an
n point is

```math
2v-7u+2\text{ is a square or zero modulo }p.\qquad\text{(8)}
```

This first filter excludes five of the twenty-five primes. Combining
it with existence of a norm-one m point excludes nine. Requiring (8)
for the m point as well excludes ten. The final joint annihilator
test excludes sixteen. These weaker methods were useful but do not
capture all generator restrictions. In particular p=13512539 survives
both square tests and fails the stronger power test.

One optional algebraic diagnostic is the product of `trace+2` over the
two n points. From the sum and product of the roots of P it equals

```math
\frac{4319742245}{110624768}
=\frac{5(7\cdot13\cdot17\cdot19)^2}{2^{19}\cdot211}.
```

Its rational square class is **2110**. This diagnostic is not needed
by the certificates, which directly check the two residues.

Passing a trace test, a norm test, or an annihilator test does not
establish an integer center. Nor does it produce an accepting core or
a nonpalindromic orbit. We stop each claim at the implication proved.

## 7. Eight complete offset exclusions

The inherited theorem says `C | 5*V_h`. At an integer center C is odd
and prime to three. Its five-adic exponent is at most `1+v5(V_h)` on
terminal h=3 mod5 or early h=2 mod5, and at most one otherwise.
Apply these facts before removing the sixteen forbidden primes.

The exact factorizations before the new removals are:

| Direction | h | Sharp bound after removal of 2 and 3 |
| --- | ---: | --- |
| terminal | 13 | 5^2 * 315540937 * 9595255099 |
| terminal | 14 | 5 * 13 * 131 * 98429 * 1353455767949 |
| terminal | 15 | 5 * 11 * 73 * 541 * 13512539 * 579336827 |
| terminal | 16 | 5 * 157 * 19801 * 32938729 * 531696251 |
| early | 13 | 5 * 37691 * 97879 * 6749136113911 |
| early | 14 | 5 * 13 * 5662637 * 25438889027225711 |
| early | 15 | 5 * 11 * 119173 * 837531649 * 25481701409 |
| early | 16 | 5 * 47 * 4001 * 2189491 * 1079344395173203 |

Both V values at h=13 have five-adic valuation one; only the terminal
direction lies on its exceptional root branch, so early h=13 retains
only one factor of five. All six other V values have valuation zero.

Every possible C must be a signed divisor of the resulting bound and
must satisfy `C=5 mod8`. The exact enumeration shrinks from 118 targets
to 31, with per-line counts 2,4,8,2,4,2,8,1 in the displayed order.

For each line the frozen all-offset recurrence is

```math
X_{k+4}=-11X_{k+3}-36X_{k+2}-2816X_{k+1}-65536X_k.
```

We enumerate complete recurrence states modulo successive odd primes
less than 500. A target is impossible when its residue never occurs
as the first coordinate in a closed full-state orbit. State closure
proves an all-k exclusion; controls through k=32 only cross-check the
exact coefficient representations. All 31 targets are removed. Full
excluding orbits, all scanned moduli including those removing no
target, exact signed divisors, and all 33 C,D controls are saved.

## 8. Exact certification and reproduction

The producer embeds 52 recursive Lucas primality certificates, each
with a complete factorization of N-1 and a witness w satisfying

```math
w^{N-1}=1\pmod N,\qquad
\gcd(w^{(N-1)/q}-1,N)=1\quad\text{for every prime }q\mid N-1.
```

All factor primes are recursively certified; leaves at most 1000 are
trial-divided. This proves primality, rather than merely reporting a
probable-prime test. The exact product of the certified factors is
checked against every derived bound. System factorization was used
only to propose factors during discovery; reproduction uses no
external factorization program or scratch file.

Run from the repository root:

```sh
python3 scripts/joint_torus_annihilators.py
python3 scripts/joint_torus_annihilators_validate.py
```

The producer uses the quadratic-algebra multiplication (1). The
independent validator imports no producer arithmetic and uses direct
2-by-2 matrix multiplication and exponentiation for all group checks.
It expands the determinant and the eliminated quadratic independently,
checks completeness of both candidate sets, reconstructs the all-offset
quartic operator identity, replays every recurrence orbit, and
reconstructs C,D controls from the original cubic/quadratic
joint recurrences through the required indices n,m<=48.

The checkpoint is `results/resolution_checkpoint_verification.json`,
SHA-256
`a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec`.
The validator preserves its 801 non-overview bindings. All frozen
artifacts are left untouched; only this new five-file package is added.

The old scan limits remain: odd primes below 500, at most 1,000,000
transitions per modulus, and finite k controls 0 through 32. The
annihilator calculation uses modular powers at already certified bound
factors, not recurrence-orbit enumeration at those large moduli. There
is no new integer rectangle, GPU run, base-1634 trajectory extension,
or offset h>=17 experiment in this package.
