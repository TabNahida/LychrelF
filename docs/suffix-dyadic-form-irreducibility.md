# Direct center forms stay irreducible under every dyadic multiplication

## The arithmetic route tested

Factoring a center numerator into two coprime integer forms could give an
index bound even when the factors have degree greater than one. At an
integer center their nonzero values divide a bounded integer, and a
resultant or a positive sum of squares can then control the underlying
Lucas coordinates. This is a legitimate potential extension of the
[split-column bounds](suffix-split-index-bounds.md).

There is an important distinction from the preceding
[shifted scalar eliminants](suffix-shifted-factor-obstruction.md).
Those eliminants multiply the desired residual by a reflected residual.
A factor of that product need not divide the desired center numerator.
Here we instead construct the **actual homogeneous center form** and
derive its exact proportionality to C_n.

The result is an obstruction to this proposed factor method:

> For every canonical suffix length k>=2, every integer column r with
> positive nonsquare discriminant, every multiplier ell=2^a with a>=1,
> and every fixed integer shift delta, the direct homogeneous center
> form of degree ell is irreducible over Q.

Thus repeated doubling provides no rational factorization into useful
lower-degree integer forms in any nonsplit column. This includes even
degree factors that the earlier scalar theorem did not rule out.
The old unshifted quartic calculation was only the a=2, delta=0 case.

The theorem adds no excluded seven-edge forms. The remaining count is
still 204,058,308. The dyadic restriction is essential: Section 7 exhibits
a genuine nonsplit quadratic-times-quartic factorization at multiplier
six. Its particular progression was already forbidden modulo three.
Other odd multiplier structures and unrelated constructions remain open.

## 1. The target and the direct homogeneous form

Retain

```text
U0=0, U1=1, U_(j+2)=U_(j+1)-4U_j,
V_j=2U_(j+1)-U_j,
L=4^k.
```

The original numerator formulas and targets are

```text
C_n=-U_J+64r*4^n, J=2n+2k+4, w=4r/L  [odd],
C_n= U_J+64r*4^n, J=2n+2k+3, w=-8r/L [even].
```

Put `D=4-15w^2`. Then

```text
D=4*Delta/L^2,
Delta=L^2-60r^2 [odd], L^2-240r^2 [even].       (1)
```

Assume Delta>0 is nonsquare. Hence D>0 is nonsquare as well.
Write `s=sqrt(-15)`, `lambda=(1+s)/4`, and

```text
lambda^delta=(A+s*B)/2, A^2+15B^2=4.           (2)
```

For every integer delta, A,B are rational. Negative shifts are obtained
by replacing B with -B. As proved in the shifted note, A is always
nonzero and B=0 exactly at delta=0.

Let ell=2h be any positive even multiplier for now, and write

```text
(v+s*u)^ell=E_ell(u,v)+s*O_ell(u,v),
N(u,v)=v^2+15u^2.
```

The actual homogeneous form is

```text
G_(ell,delta,w)(u,v)=A*O_ell(u,v)+B*E_ell(u,v)-w*N(u,v)^h. (3)
```

It has rational coefficients with power-of-two denominators for our
canonical targets. Clearing those denominators gives an integer form;
irreducibility over Q is unaffected by that constant multiplier.

To check exactly which integer quantity is being factored, set
`u=U_m`, `v=V_m`, so `N=4^(m+1)` and
`lambda^m=(v+s*u)/(2*2^m)`. For `J=ell*m+delta`, equation (3) gives

```text
G(U_m,V_m)=N^h*(U_J/2^J-w)
          =2^(ell-delta)*(U_J-w*2^J).          (4)
```

Consequently it equals `-2^(ell-delta)*C_n` in the odd case and
`+2^(ell-delta)*C_n` in the even case, whenever J has the indicated
canonical phase. This is an exact identity, including when its dyadic
constant is fractional. No additional unbounded reflected residual
appears in (4).

## 2. Convert the slope equation to a binomial

Set `z=v/u` and

```text
T=(z+s)/(z-s).
```

For real z, T has complex absolute value one. Also
`T^h=(z+s)^ell/(z^2+15)^h`. Therefore `G(1,z)=0` is equivalent to

```text
lambda^delta*T^h-lambda^(-delta)*T^(-h)=s*w.
```

With `Y=lambda^delta*T^h`, this is

```text
Y^2-s*w*Y-1=0,
Y=(s*w +/- sqrt(D))/2.                        (5)
```

Define the fields and one target

```text
K=Q(s), E=Q(sqrt(D)), F=K*E,
c=lambda^(-delta)*(sqrt(D)+s*w)/2.             (6)
```

Since E is real quadratic and K is imaginary quadratic, F has degree
four over Q and degree two over K. The slope equation on one branch is
`T^h=c`.

The coefficient of z^ell in `G(1,z)` is B-w. It cannot vanish under
the nonsplit hypothesis: w=B would imply `D=A^2` by (2). Thus the
degree really is ell. Equivalently T=1 is not a root of either branch
in (5), so the inverse transformation

```text
z=s*(T+1)/(T-1)                               (7)
```

has no omitted root at infinity.

## 3. A relative norm that is never a square

The nontrivial automorphism of F/K negates sqrt(D) and fixes s. Taking
the norm of (6) gives the exact identity

```text
Norm_(F/K)(c)
 =lambda^(-2delta)*(s*w+sqrt(D))*(s*w-sqrt(D))/4
 =-lambda^(-2delta).                          (8)
```

The last equality uses `D+15w^2=4`. The right side is minus a square
in K. The number -1 is not a square in K: expanding
`(x+y*s)^2=-1`, with x,y rational, forces xy=0. If y=0, x^2=-1 is
impossible; if x=0, y^2=1/15 is not a rational square.

Therefore c is not a square in F. Neither is -c, because F/K has
degree two and `Norm(-c)=Norm(c)`. This simultaneous obstruction to
c and -c is what makes repeated doubling tractable; checking only
the first quadratic extension would not suffice.

## 4. Every successive quadratic extension is necessary

We use an elementary binomial lemma.

> If c and -c are nonsquares in a characteristic-zero field F, then
> `X^(2^j)-c` is irreducible over F for every j>=0.

For j=0 the polynomial is linear. For j=1 this is the nonsquareness
of c. Suppose j>=1 and `X^(2^j)-c` is irreducible. Let t be one of its
roots and put H=F(t), so `[H:F]=2^j`. Its minimal polynomial gives

```text
Norm_(H/F)(t)=(-1)^(2^j+1)*c=-c.               (9)
```

If t were a square in H, its norm would be a square in F, contradicting
the nonsquareness of -c. Thus adjoining sqrt(t) doubles the degree.
That square root satisfies `X^(2^(j+1))-c`, whose degree equals the
extension degree, so this next polynomial is irreducible. Induction
proves the lemma. No general binomial irreducibility theorem is invoked.

Apply it to h=ell/2, now assuming ell=2^a. Every root T of `T^h=c` satisfies

```text
[F(T):F]=h.                                   (10)
```

This proves the entire tower, rather than inferring larger degrees
from low-degree factorization experiments.

## 5. Descend from F to the rational slope

The two targets in (5) have complex absolute value one, because
`D+15w^2=4`. Every h-th root T of c therefore lies on the unit circle.
It is not one, as established above. Equation (7) then gives a real z.
The two branches are distinct since D>0; their h-th roots are also
distinct. Thus `G(1,z)` has ell distinct real roots.

For a root belonging to (6), put `Y=lambda^delta*T^h`. Its complex
conjugate is `Y^(-1)`. Equation (5) gives

```text
Y+conjugate(Y)=sqrt(D).                       (11)
```

The left side is a rational function of z with rational coefficients:
the terms involving s cancel. Its denominators are nonzero because
`z^2+15>0`. Hence `E` is a subfield of `Q(z)`.

Explicitly, that rational function is

```text
sqrt(D)=(A*E_ell(1,z)-15B*O_ell(1,z))/(z^2+15)^h. (11a)
```

The underlying polynomial identity is
`(A*E-15B*O)^2+15(A*O+B*E)^2=4*N^ell`.
Subtracting `D*N^ell` from the first square leaves
`-15*G*(A*O+B*E+w*N^h)`. Thus (11a) also follows by exact polynomial
substitution at G=0, with no appeal to approximate complex values.

By (7), `F(T)=F(z)`. Since E is already in Q(z),

```text
F(z)=Q(z,s).
```

The field Q(z) is real and s is not real, so adjoining s has degree
exactly two. Combining this with (10) and `[F:Q]=4` gives

```text
2*[Q(z):Q]=[F(z):Q]=4h,
[Q(z):Q]=2h=ell.                             (12)
```

The polynomial `G(1,z)` has degree ell and a root of degree ell over
Q. It is therefore irreducible. Homogenization proves irreducibility
of (3) as a binary form. This completes the all-length, all-shift,
all-dyadic-multiplier theorem.

## 6. A split positive control

The nonsplit hypothesis cannot be dropped. Take the odd k=7 column
`r=1024`, so `w=1/4`, `D=49/16`, and Delta is square. At ell=4 and
delta=0, (3) factors exactly as

```text
-4G(u,v)
 =(v^2-2uv-15u^2)*(v^2-30uv-15u^2).           (13)
```

This is a genuine factorization of the direct center form, not of
an eliminant multiplied by another residual. The column was already
covered by the split theorem. The certificate checks all coefficients
of (13).

## 7. A nonsplit non-dyadic factorization and its limitation

Take the odd k=7 column `r=753`, so `w=753/4096`, with ell=6 and
delta=0. Set

```text
q=1/16, N=v^2+15u^2, H=4uv,
P3(q)=3q-15q^3=753/4096=w.
```

The triple-angle identity gives the exact factorization

```text
G(u,v)
 =(H-qN)*[3N^2-15*(H^2+qHN+q^2*N^2)].         (14)
```

The first factor is a rational quadratic with discriminant `1009/64`,
a nonsquare. The second is quartic; they have no common projective
zero. Indeed substituting H=qN in the second factor gives
`(3-45q^2)*N^2=(723/256)*N^2`. The conic N and the first factor
cannot vanish together at a nonzero projective point, since N=H=0
would require both uv=0 and v^2+15u^2=0. Thus a product bound on these
two integer factors could in principle yield a coordinate bound.

However, this particular progression has no integer centers already:
`J=6m=2n+18` forces n=0 modulo three, and r=753 is divisible by
three. The frozen unshifted cubic proof gives C=0 and D_n=1 modulo
three on that progression. Formula (14) is therefore a useful control
on the scope of the irreducibility theorem, not a newly excluded form.

This example also explains why individual factors being indefinite
would not by itself rule out a factor method. Two coprime homogeneous
forms have no common zero on the real unit circle, so the sum of their
squared values has a positive minimum there. If both nonzero integer
values are bounded, homogeneity gives a coordinate bound. In the
dyadic case the obstruction is stronger: there are no proper rational
factors to start with.

## 8. Verification and failed shortcuts

The producer constructs E_ell,O_ell by multiplication in `s^2=-15`.
The independent validator instead expands their binomial coefficients,
uses the original Lucas recurrence for exact values, and checks (4)
against the canonical C_n formula wherever the phase and n are legal.
It separately checks the relative-norm identity (8), the determinant
norm in (9), the real trace recovery (11), and both factorizations.

The finite coefficient controls use ell=2,4,8,16 and shifts -3 through
3. These are implementation checks, not limits in the theorem. The
extension argument proves all powers of two and all integer shifts.
No numerical polynomial factorization is used as proof of irreducibility.

The discarded shortcut was to take the even-degree factors of a
scalar eliminant as integer divisors of C_n. Elimination also introduces
the reflected residual, so that inference is invalid without an
additional gcd argument. Deriving (4) first avoids that mistake.
Another insufficient approach would be to prove only that c is
nonsquare: the repeated norm argument also needs -c nonsquare, as
(9) explicitly shows.

The result rules out splitting the direct dyadic form over Q into proper
rational factors. It does not rule out arithmetic bounds that use
irreducibility or other properties of the form. It also does not prove
all direct even-multiplier forms irreducible, exclude
new all-index forms, classify all core bases, or construct a new
ordinary Lychrel family.

## Reproduction and preservation

```sh
python3 scripts/certify_suffix_dyadic_forms.py
python3 scripts/validate_suffix_dyadic_forms.py
```

The certificate and independent replay are
[`suffix_dyadic_forms.json`](../results/suffix_dyadic_forms.json) and
[`suffix_dyadic_forms_validation.json`](../results/suffix_dyadic_forms_validation.json).
Both preserve all 934 non-overview bindings of
`results/padding_checkpoint_verification.json`, SHA-256
`17d01c35435141e04466e49ebf005b7ece1fbf76a2250e5f73ca05479b352091`.
Only new files are added. No support frontier, divisor scan, prime
scan, modular orbit, or base-1634 trajectory is extended.
