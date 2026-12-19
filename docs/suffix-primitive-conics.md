# Universal primitive normalization of fixed-suffix conics

Every canonical odd or even center row has coprime coordinates. More
strongly, the C numerators at any three consecutive nonnegative hierarchy
indices have gcd one, independently of the affine offsets. Thus the
normalization factor previously checked separately for every five-edge
band form is always one, at every suffix length. The raw canonical conic
has content exactly 225.

The modulo-fifteen carry theorem also reduces its primitive constant to
one small positive-definite binary quadratic form. These statements
simplify arithmetic classification; they do not classify all suffix
lengths or prove a new ordinary Lychrel family.

## 1. Canonical rows stay primitive

Use the conventions of [suffix nondegeneracy](dyadic-suffix-nondegeneracy.md).
For length k, the odd row is `(-1,4) A^k`, with k>=0, and the even row is
`(-7,-2) A^(k-1)`, with k>=1, where

```text
A = [[-3,-2],[2,-4]], det(A)=16.
```

Both initial rows have gcd one, first coordinate odd, and second
coordinate even. Multiplication by A preserves these parity properties.
If an odd prime divided both coordinates of a new row, invertibility of
A modulo that prime would force it to divide both previous coordinates.
Induction excludes every odd prime, while the odd first coordinate
excludes two. Therefore `gcd(a,c)=1` for every canonical center row.

This argument uses the canonical denominator convention: cancelling or
rescaling a residual before applying the theorem requires separate
accounting. It also includes the zero-edge odd row, which is not an
even-center case.

## 2. Every consecutive numerator triple is primitive

The first three C numerators are

```text
C0 = a+10c+16d,
C1 = 9a+26c+64d,
C2 = 49a+170c+256d.
```

All are odd. Eliminate d by setting

```text
L = C1-4C0 = 5a-14c,
M = C2-4C1 = 13a+66c.
```

The exact Bezout relations are

```text
66L+14M = 512a,
-13L+5M = 512c.
```

Any common divisor of C0,C1,C2 is odd and divides both 512a and 512c.
The preceding row theorem forces that divisor to be one. This proves
the assertion for every integer d; neither e nor the center congruence
is needed.

The numerator recurrence is

```text
C_(n+3) = 64C_n+12C_(n+1)-3C_(n+2).
```

Its transfer matrix has determinant 64. Oddness persists, and the
matrix is invertible modulo every odd prime. Thus an odd prime dividing
a later consecutive triple would divide the initial triple. Every
consecutive triple has gcd one. In particular, the common factor of
the first three (C,D) pairs is one, regardless of e. This is stronger
than merely saying that each C_n is odd and nonzero; individual terms
can certainly have odd factors.

## 3. Exact content of the raw conic

Write

```text
H = 4a^2+2ac+4c^2,
s = (2a+8c)/15,
j = d+s, h = e-s.
```

The existing row identities give integer s and

```text
H = 60*16^k  (odd),
H = 15*16^k  (even).
```

The raw coefficients, in the order C^2, CD, D^2, CE, DE, E^2, are

```text
225*38, -225*29, 225*8,
3600*(-76j+29h), 3600*(29j-16h),
256*225*(38j^2-29jh+8h^2)-3000H.
```

The first three coefficients have gcd exactly 225. Both mixed terms
are divisible by 225 because 3600=16*225. Finally 3000H/225 equals
`800*16^k` or `200*16^k`, so the last coefficient is also divisible by
225. Hence the full content is exactly 225. No form-by-form gcd or
additional primitive C,D rescaling remains.

## 4. The modulo-fifteen lattice gives a quadratic normal form

The [all-length carry potential](suffix-band-compression.md) proves
`d+e=0 modulo 15` for every genuine center suffix from `00001100`.
Put `u=(d+e)/15`. Then h=15u-j, and direct expansion gives

```text
38j^2-29jh+8h^2 = 75*(j^2-9ju+24u^2).
```

Define `F(j,u)=j^2-9ju+24u^2`. Its positivity is exact:

```text
4F = (2j-9u)^2+15u^2.
```

The primitive conic constant is consequently

```text
Z = 19200*F(j,u)-800*16^k  (odd),
Z = 19200*F(j,u)-200*16^k  (even).
```

For every allowed k and every integer j,u, `Z=1 modulo 3` and
`25 divides Z`. In particular Z never vanishes. This sharpens the
previous nondegeneracy conclusion to an exact primitive residue and
exhibits a universal factor 25. Positive definiteness of F does not
imply that Z is positive; the subtracted length term matters.

For k>=2 the useful smaller form is

```text
Z = 6400*(3F-32*16^(k-2))  (odd),
Z = 6400*(3F- 8*16^(k-2))  (even).
```

Therefore the absolute odd part of Z is exactly 25 times the absolute
odd part of the expression in parentheses. The boundary cases k=0
and k=1 use the preceding formula, avoiding negative powers.

At an integer center, C_n divides D_n. Since C_n is odd and the
primitive conic vanishes at (C_n,D_n,4^n), reducing it modulo C_n
shows C_n divides Z. These formulas yield the same finite signed
odd-divisor target list as the previous normalization, with no
normalization ambiguity. They do not prove that a target occurs, that
the resulting base is legal, or that the carry word has valid digits.

## 5. Verification and limits

The certificate records the exact matrix, elimination, content, and
quadratic identities. Independent verification expands these identities
over integers and reconstructs the raw conic for every one of the
537,699 frozen five-edge band forms. The reconstructed odd constants
are compared by complete ordered digests, not sampled values. Controls
at larger lengths check implementation behavior; the induction and
polynomial identities above supply the unbounded conclusions.

The implementation rejects noncanonical row scalings and offsets that
violate the proved modulo-fifteen hypothesis. Passing those algebraic
checks is only a necessary carry condition: many such inputs are not
realizable digit words. No finite control list is used to infer that
all suffixes accept or that a numeral trajectory continues forever.

```bash
python3 scripts/certify_suffix_primitive_conics.py
python3 scripts/validate_suffix_primitive_conics.py
python3 -m unittest tests.test_suffix_primitive_conics
```
