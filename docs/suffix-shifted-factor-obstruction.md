# Shifted Lucas scalar factors preserve the column discriminant

## Result and scope

The [unshifted multiplier note](suffix-odd-multiplier-obstruction.md)
left shifted substitutions as a possible way to obtain integer factors
and index bounds in nonsplit suffix columns. The following theorem closes
the rational scalar version of that route, at every canonical suffix
length, every positive multiplier, and every fixed integer shift.

Let `J=ell*m+delta`. Substitute either normalized scalar coordinate
`z=U_m/2^m` or `x=V_m/2^m` into the canonical center numerator, and
eliminate the other coordinate using its norm conic. If the column
discriminant is nonsquare, **every irreducible rational factor of the
resulting eliminant has even degree**, in each of these cases:

* The U coordinate with an odd multiplier and any nonzero shift.
* The U coordinate with an even multiplier and any shift, including zero.
* The V coordinate with any positive multiplier and any shift.

In particular, none has a rational linear factor. The precise exception
is an odd multiplier, zero shift, and the U coordinate. That exception is
essential: the frozen length-nine quintic example has a nonsplit column
and the rational root `1/8`.

The theorem classifies this obstruction to scalar factors, not all
factorizations or all shifted substitutions. It does not exclude a new
seven-edge form. The **204,058,308** nonsplit supported forms remain
unresolved. Higher even-degree factors, factors of homogeneous forms in
other coordinates, and other Diophantine bounds remain possible routes.

## 1. The target and its discriminant

Use the frozen canonical notation `L=4^k`, `k>=2`, and the integer column
coordinate r. With

```text
U0=0, U1=1, U_(j+2)=U_(j+1)-4U_j,
V_j=2U_(j+1)-U_j,
```

the exact center numerators are

```text
C_n=-U_J+64r*4^n, J=2n+2k+4 [odd],
C_n= U_J+64r*4^n, J=2n+2k+3 [even].
```

Normalize the formal equation C=0 by its power of two. Its target is

```text
w = 4r/L  [odd],
w =-8r/L  [even].
```

Writing the column discriminant as Delta gives

```text
Delta=L^2-60r^2  [odd],
Delta=L^2-240r^2 [even],
4-15w^2 = 4*Delta/L^2.                         (1)
```

Thus `4-15w^2` and Delta have exactly the same rational square class.
The center numerators themselves are odd and nonzero at actual
nonnegative indices. Using their formal zero equations here is the
standard algebraic factorization step; a rational polynomial root is
not an actual center or a realized Lucas index.

The theorem applies whenever Delta is a nonsquare rational number. The
unresolved nonpositive-norm band has Delta>0. Zero Delta is impossible
for integral r and nonzero L, since neither 60 nor 240 is a rational
square. When Delta is a square, the previously proved split-column
index theorem already applies.

## 2. Normalize the Lucas conic and the shift

Put `s=sqrt(-15)` and `lambda=(1+s)/4`. Then

```text
lambda^m=(v_m+s*z_m)/2,
v_m=V_m/2^m, z_m=U_m/2^m,
v_m^2+15z_m^2=4.                              (2)
```

For negative indices, (2) defines the normalized coordinates directly:
`v_(-m)=v_m` and `z_(-m)=-z_m`. No integrality assertion for unnormalized
negative-index U terms is needed.

For a fixed integer shift delta, write

```text
lambda^delta=(A+s*B)/2,
A^2+15B^2=4.                                 (3)
```

The coordinates A,B are dyadic rationals. Crucially, A is never zero,
and B is zero exactly when delta=0. To prove this for every shift, note
that lambda is not a root of unity: its rational trace is 1/2, whereas
the trace of an algebraic integer to Q is an integer. If A vanished at
a nonzero shift, `lambda^(2delta)=-1`; if B vanished there,
`lambda^(2delta)=1`. Either would make lambda a root of unity. At shift
zero, `(A,B)=(2,0)`.

If `lambda^(ell*m)=(a+s*b)/2`, the shifted target equation is simply

```text
2w=A*b+B*a.                                   (4)
```

The proof below uses only the conic identities and (4). It does not
bound the shift or multiplier.

## 3. Odd multipliers in the U coordinate

For odd ell, there are integer polynomials P_ell,Q_ell with

```text
b=P_ell(z), a=v*Q_ell(z), v^2=4-15z^2,
(4-15z^2)*Q_ell(z)^2+15*P_ell(z)^2=4.          (5)
```

For example,

```text
P1=z,                 Q1=1,
P3=3z-15z^3,          Q3=1-15z^2,
P5=5z-75z^3+225z^5,  Q5=1-45z^2+225z^4.
```

These follow by expanding `(v+s*z)^ell/2^(ell-1)` and replacing v^2
by `4-15z^2`. They also follow from the integer trace recurrence in
Section 5. In particular deg(P_ell)=ell.

Eliminate v from (4). Before any division by a polynomial value, the
result is

```text
(2w-A*P)^2-B^2*(4-15z^2)*Q^2=0.
```

Using (3),(5), it is exactly four times

```text
F_odd(z)=P_ell(z)^2-w*A*P_ell(z)+w^2-B^2.       (6)
```

Explicitly, the undivided expression expands to
`4w^2-4w*A*P+(A^2+15B^2)*P^2-4B^2`; replacing the parenthesized
coefficient by four gives (6). No value of P or Q is cancelled.

Its quadratic discriminant in the auxiliary quantity P is

```text
(w*A)^2-4*(w^2-B^2)=B^2*(4-15w^2).             (7)
```

Equivalently, every root zeta of (6) satisfies

```text
(2P_ell(zeta)-w*A)^2=B^2*(4-15w^2).            (8)
```

For delta!=0, B is nonzero. If zeta were rational, (8) would make
`4-15w^2`, and hence Delta, a rational square. This proves the rational
linear-factor obstruction without assumptions about Q_ell(zeta).

At shift zero B=0 and A=2, so (6) is `(P_ell(z)-w)^2`. The argument
then gives no square-class information. This is precisely the
unshifted odd-multiplier exception, not a missing case to discard.

## 4. Every even multiplier in the U coordinate

For even ell, the parity of the same binomial expansion gives

```text
a=H_ell(z), b=v*R_ell(z),
H_ell(z)^2+15*(4-15z^2)*R_ell(z)^2=4.           (9)
```

Here H_ell has degree ell; for ell=2,
`H2=2-15z^2` and `R2=z`. Elimination of v from (4) yields

```text
(2w-B*H)^2-A^2*(4-15z^2)*R^2=0.
```

Fifteen times this expression is four times

```text
F_even(z)=H_ell(z)^2-15w*B*H_ell(z)+15w^2-A^2. (10)
```

Here the exact expansion is
`60w^2-60w*B*H+(A^2+15B^2)*H^2-4A^2`, again using only (3).

Its auxiliary discriminant is

```text
(15w*B)^2-4*(15w^2-A^2)=A^2*(4-15w^2).        (11)
```

Since A is nonzero for every shift, the same rational-root obstruction
holds with no shift exception. This covers all even multipliers in
this normalized scalar coordinate. It does not extend the frozen
first-doubling theorem about all rational quadratic factors to every
later doubling: higher even-degree factors are still possible here.

## 5. Every multiplier in the companion coordinate

Take `x=v` as the scalar coordinate. Define integer polynomials by

```text
C0=2, C1=x, C_(ell+1)=x*C_ell-C_(ell-1),
D0=0, D1=1, D_(ell+1)=x*D_ell-D_(ell-1).
```

These polynomial names C,D are unrelated to the original center
coefficients C_n,D_n. If `t+t^(-1)=x`, then

```text
C_ell=t^ell+t^(-ell),
D_ell=(t^ell-t^(-ell))/(t-t^(-1)),
C_ell^2+(4-x^2)*D_ell^2=4.                    (12)
```

The identities are polynomial identities, so they include x=+/-2
without dividing by zero at those values. The multiplier coordinates
are `a=C_ell(x)`, `b=z*D_ell(x)`, with `15z^2=4-x^2`.
Eliminating z from (4) gives the polynomial

```text
F_V(x)=C_ell(x)^2-15w*B*C_ell(x)+15w^2-A^2.    (13)
```

Its auxiliary discriminant is again (11), and A is always nonzero.
Therefore every positive multiplier and integer shift in the V
coordinate is subject to the same obstruction.

## 6. The stronger even-degree conclusion

Let f be any irreducible rational factor of one of the covered
eliminants, and let zeta be a root of f. Equations (8) and (11), with
their nonzero rational multiplier, show

```text
Q(sqrt(4-15w^2)) is a subfield of Q(zeta).      (14)
```

For a nonsplit column the left field has degree two. The tower law
therefore forces deg(f) to be even. This is stronger than merely
excluding rational roots: no odd-degree irreducible factor can occur.
It does not prove the entire eliminant irreducible. In particular,
quadratic factors can still exist and do not provide the two bounded
integer linear factors used by the split-column growth argument.

The argument also identifies the underlying reason the proposed shift
does not help. Rational scalar elimination retains the original
quadratic discriminant field inside every root field. Moving the Lucas
index changes the rational coefficients but does not remove that field.

## 7. Controls, failed approaches, and limits

The first attempted proof was to divide (4) by the companion
polynomial Q_ell and prove it had no rational zero using a
root-of-unity argument. This is unnecessary. Keeping the undivided
eliminant and completing its square gives (8) directly, including any
vanishing companion values. The only nonvanishing facts needed are
the shift coordinates A,B established in Section 2.

The certificate retains three nonsplit controls, two split positive
controls, and the essential unshifted exception:

| Case | k | r | ell | delta | Scalar | Rational-root control |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| Nonsplit shifted cubic | 7 | 1 | 3 | 1 | U | None |
| Nonsplit even doubling | 7 | 1 | 2 | 0 | U | None |
| Nonsplit companion cubic | 7 | 1 | 3 | 0 | V | None |
| Split shifted cubic | 7 | -1792 | 3 | 1 | U | 1/2 |
| Split even doubling | 7 | 896 | 2 | 0 | U | 1/4 |
| Nonsplit unshifted exception | 9 | 31810 | 5 | 0 | U | 1/8 |

For the last row,
`P5(1/8)=15905/32768=4*31810/4^9`, agreeing with the frozen exception.
Its discriminant is nonsquare, so dropping the shift exception would
make the theorem false. The rational roots in this table test the
polynomial algebra; they do not assert a zero actual C_n, a legal
insertion index, an accepting core, or a Lychrel number.

The producer builds trace polynomials by recurrence and derives the
U-coordinate polynomials by parity and substitution. The independent
validator uses binomial expansion, direct undivided elimination, and
formal multivariate identities for the two discriminants. It also
checks normalized Lucas addition at positive and negative indices.
The finite polynomial and shift controls check implementations; the
identities and field-degree argument above establish the unbounded
theorem. No root scan, support enumeration, divisor scan, prime scan,
or new recurrence-orbit search is needed.

The result rules out this potential source of new scalar linear factors.
It does not produce a smaller remaining form count or an all-index
joint-center obstruction. It also does not classify nonlinear factors
of the unshifted odd polynomials, arbitrary rational combinations of
U,V,2^m, or nonconstant shifts depending on m. Those distinctions are
necessary when choosing another arithmetic route.

## Reproduction and preservation

```sh
python3 scripts/certify_suffix_shifted_factors.py
python3 scripts/validate_suffix_shifted_factors.py
```

The certificate is
[`suffix_shifted_factors.json`](../results/suffix_shifted_factors.json),
and the replay report is
[`suffix_shifted_factors_validation.json`](../results/suffix_shifted_factors_validation.json).
Both preserve the 901 non-overview bindings of
`results/language_checkpoint_verification.json`, SHA-256
`3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444`.
Only new files are added. The frozen seven-edge count, joint-prime
density results, and base-1634 trajectory are unchanged.
