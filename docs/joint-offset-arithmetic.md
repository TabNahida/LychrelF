# Arithmetic restrictions on every joint offset

**English** · [简体中文](joint-offset-arithmetic.zh-CN.md) · [Topic index](topics.md)

## 1. Scope and results

This note continues [joint-offset-resultants.md](joint-offset-resultants.md).
For the same two-anchor family the integer center equation is
`C[n,m]*B+D[n,m]=0`, where B is the numeral base. Write

```math
\mathcal T_h:(n,m)=(k,k+h),\qquad
\mathcal E_h:(n,m)=(k+h,k),\qquad h,k\ge0.
```

The preceding result proved, for an integer center,

```math
C\mid5^{5+2[h\equiv4\pmod5]}V_h.
```

This note strengthens that necessary condition for every offset:

1. Every odd prime divisor of V, other than 11 and 13, splits in the
   quadratic field with discriminant -8151. The primes 3, 7, 19, and 3299
   never divide V. Moreover,
   `v11(V_h)=[3 divides h]` and `v13(V_h)=[7 divides h]`.
2. For an integer center, `v5(C)<=1` outside one offset class modulo 5,
   and `v5(C)<=2` outside one smaller class modulo 25. The exceptional
   classes are 3 modulo 5 and 3 modulo 25 in the terminal direction;
   they are 2 modulo 5 and 22 modulo 25 in the early direction.
3. In contrast, `v5(V_h)` is unbounded. For every e>=1, exactly two
   offset classes modulo `5^e` have `5^e | V_h`. Each class lifts uniquely
   at the next level. This is an all-level proof, not an extrapolation
   from the saved first eight levels.
4. Both directions at offsets 9, 10, 11, and 12 are completely excluded.
   These are eight infinite sequences. No orbit or prime-scan cap was
   increased. A surviving coefficient in an earlier C-only scan is
   explained by an exact negative-index anchor and eliminated using D.

Combined with the frozen preceding packages, every additional accepting
pair must satisfy

```math
n,m\ge3,\quad |n-m|\ge13,\quad n\equiv0\text{ or }2\pmod3,
\quad B\equiv n\pmod3.
```

These are necessary conditions only. The known origin is unchanged;
arbitrary offsets remain open, and no new ordinary Lychrel family is
claimed here. All old files and all 735 non-overview hash bindings in the
frontier checkpoint are preserved.

## 2. Coordinates and discriminant

Use the offset coordinates from the preceding package:

```math
z_h=\binom{a_h}{b_h}=M^h\binom01,\qquad
M=\begin{pmatrix}-7&1\\-16&0\end{pmatrix},\qquad
Q(a,b)=16a^2-7ab+b^2=16^h.
```

No odd prime divides both coordinates. The two positive quadratic forms
are

```math
\begin{aligned}
V_T(a,b)&=430260736a^2-194976496ab+27908023b^2,\\
V_E(a,b)&=432918391a^2-195735826ab+27908023b^2.
\end{aligned}
```

Each coefficient triple is primitive. Its discriminant is

```math
\Delta=-10015072072701696=-8151(1108464)^2,
```

where `8151=3*11*13*19` is squarefree and
`1108464=2^4*3*7*3299`. Since -8151 is 1 modulo 4, it is the
fundamental field discriminant.

If an odd prime p does not divide Delta and divides V(a_h,b_h), the
primitive projective pair `(a_h:b_h)` is a zero of a nondegenerate
binary quadratic form over F_p. Such a zero exists only when Delta is
a quadratic residue. This includes points at infinity: if the leading
coefficient in the dehomogenized polynomial vanishes, its discriminant
is a nonzero square. Thus

```math
\left(\frac{-8151}{p}\right)=1.
```

No factorization conjecture or distribution assumption about the orbit
is used. The discriminant-dividing primes need a separate argument.

## 3. Exceptional primes and exact valuations at 11 and 13

For p=3,7,19,3299, each reduced form has just one projective zero. Its
coordinate a is nonzero, so put t=b/a. The following table is exact.

| p | t for V_T | t for V_E | Q(1,t) modulo p |
| ---: | ---: | ---: | ---: |
| 3 | 2 | 2 | 0 |
| 7 | 6 | 1 | 3 |
| 19 | 14 | 12 | 0 |
| 3299 | 905 | 2401 | 1152 |

The two nonzero values are quadratic nonresidues at their respective
primes. But `Q(a_h,b_h)=16^h` is a nonzero square modulo every odd prime.
Multiplication by the square a_h^2 cannot turn any value in the last
column into that square. Hence none of these four primes divides V_h.
The certificate verifies the complete root sets and the Euler tests.

For p=11 or 13, write V=`A*a^2+B*a*b+C*b^2`. In both directions,

```math
p\nmid A,\quad p\mid B,\quad v_p(C)=1.
```

Consequently `p | V` if and only if `p | a`. Then b is a unit, and

```math
V\equiv Cb^2\pmod{p^2},
```

which has exact p-adic valuation one. The projective M-orbit of (0:1)
has period 3 modulo 11 and period 7 modulo 13. The certificate checks
that the corresponding matrix powers are nonzero scalar matrices and
that a is nonzero at every intermediate index. Therefore

```math
v_{11}(V_h)=[h\equiv0\pmod3],\qquad
v_{13}(V_h)=[h\equiv0\pmod7].
```

For an integer center these give the same upper bounds on `v11(C)` and
`v13(C)`. Also `gcd(C,2*3*7*19*3299)=1`; every other odd prime divisor
of C, apart from 11 and 13, has Legendre symbol +1 for -8151. In
particular, the special power of five in the preceding resultant bound
does not violate the splitting statement: -8151 is 4 modulo 5.

## 4. Complete modular quotients restrict the power of five in C

The frozen joint recurrences are

```math
X_{n+3,m}=-3X_{n+2,m}+12X_{n+1,m}+64X_{n,m},
```
```math
X_{n,m+2}=-7X_{n,m+1}-16X_{n,m},
```

for X=C,D. The corresponding basis transfers are

```math
U=\begin{pmatrix}4&0&0\\0&-7&1\\0&-16&0\end{pmatrix},\qquad
W=\begin{pmatrix}0&1\\-16&-7\end{pmatrix}.
```

For each e=1,2,3, exact modular multiplication verifies
`U^(2*5^e)=I` and `W^(2*5^e)=I modulo5^e`. Thus the complete square of
index residues with side `2*5^e` covers every nonnegative pair n,m.
Enumeration of that finite quotient gives the following *if and only
if* descriptions of simultaneous modular zeros:

| Modulus | Condition on n | Condition on n+m |
| ---: | --- | --- |
| 5 | no restriction | n+m=3 modulo 5 |
| 25 | n=0 modulo 5 | n+m=23 modulo 25 |
| 125 | n=10 modulo 25 | n+m=48 modulo 125 |

There are exactly 20 zero pairs in each complete basis-period table.
The certificates save every zero pair and a SHA-256 of the entire
coefficient table; the independent checker reconstructs every entry
using transfer-matrix evaluation rather than the producer's joint
recurrences. These are complete finite quotient proofs, not a sampled
large integer rectangle. The periods are sufficient periods; minimality
is not asserted.

Suppose C divides D. If `5^e | C`, both coefficients are zero modulo
`5^e`, so the table applies. In the terminal direction, h=m-n. Modulo
25, the n condition implies

```math
h=(n+m)-2n\equiv3\pmod5.
```

Modulo 125 it implies

```math
h\equiv48-2\cdot10\equiv3\pmod{25}.
```

The early direction negates h. Hence, for either direction, define

```math
r(h)=\begin{cases}
1,&h\not\equiv r_5\pmod5,\\
2,&h\equiv r_5\pmod5\text{ and }h\not\equiv r_{25}\pmod{25},\\
\infty,&h\equiv r_{25}\pmod{25},
\end{cases}
```

where `(r5,r25)=(3,3)` terminal and `(2,22)` early. Then
`v5(C)<=r(h)`. This bounds the five-adic exponent for 24 of every 25
offset classes. For finite r(h), the preceding divisor bound becomes

```math
C\mid5^{r(h)}\frac{V_h}{5^{v_5(V_h)}}.
```

Factors of two can also be removed because C is odd; V is already
coprime to three. Taking the minimum with the older five exponent
retains the sharpest bound. For the single exceptional class modulo25,
this table gives no finite upper bound; it does not prove that the
valuation is unbounded there.

## 5. Exactly two five-adic branches for V, at every depth

The coordinate transfer has the exact identity

```math
M^5=1904I+305M=1904I+5\cdot61M.
```

For every e>=1, write

```math
M^{5^e}=b_eI+5^e c_eM.
```

Binomial expansion and `M^2=-7M-16I` prove inductively

```math
b_e\equiv4\pmod5,\qquad c_e\equiv1\pmod5.
```

Indeed, in the fifth power the first nonscalar term is
`5^(e+1)*b_e^4*c_e*M`. Terms of binomial degree at least two have
valuation at least e+2. Reduction by the integer quadratic relation
cannot lower that valuation. The initial case is the displayed exact
matrix identity. Thus the *exact* five-adic order of its nonscalar
coefficient is e. In particular, translation of h by `5^e` changes z_h
only by a nonzero scalar modulo `5^e`, so divisibility of V_h by `5^e`
depends only on h modulo `5^e`.

For either V let

```math
L(z)=\nabla V(z)\cdot Mz.
```

Direct calculation at h=0,...,4 gives V=0 modulo5 exactly at h=2,3.
At these two states the values of L are respectively 3 and 2 modulo5,
in both directions. They remain nonzero at every lift, since shifts
by a multiple of five scale z modulo5, and L is homogeneous quadratic.

If `5^e | V_h`, then for j=0,...,4 the binomial expansion gives

```math
V_{h+j5^e}\equiv b_e^{2j}\left(V_h+
j5^e\frac{c_e}{b_e}L(z_h)\right)\pmod{5^{e+1}}.
```

The omitted quadratic error is divisible by `5^(2e)`, hence by
`5^(e+1)`. Both b_e and L are units modulo5. Dividing the bracket by
`5^e` leaves a nonconstant linear function of j modulo5, so exactly
one of the five lifts is a zero. Starting from the two classes 2,3
modulo5 proves that exactly two classes survive at every depth.

This proves unboundedness of `v5(V_h)` on nonnegative integer offsets:
for each e take a nonnegative representative of either root class.
No fixed representative can have infinite valuation because V_h is
strictly positive. It does not construct an integer offset with V_h=0.

The first few terminal root sets are `{2,3}` modulo5, `{2,3}` modulo25,
and `{28,52}` modulo125. The corresponding early sets are their
negatives. To see the reflection at every depth, extend the coordinates
rationally to negative indices using det(M)=16. Then

```math
z_{-h}=16^{-h}(-a_h,b_h-7a_h),
```
```math
V_E(z_h)=16^{2h}V_T(z_{-h}).
```

The scalar is a unit at five, which proves the root-set reflection.
The certificate saves the first eight lift levels as controls, including
every one of the ten tested candidates at each noninitial level.

## 6. Eight further complete offset exclusions

At offsets 9 through 12, exact evaluation and factorization of the old
necessary bound gives:

| Direction | h | Bound after removing 2 and 3 |
| --- | ---: | --- |
| terminal | 9 | 5^7 * 11 * 18301737381373 |
| terminal | 10 | 5^5 * 199 * 16478603517881 |
| terminal | 11 | 5^5 * 31 * 47 * 1033 * 6907 * 5423989 |
| terminal | 12 | 5^6 * 11 * 790417 * 21942105401 |
| early | 9 | 5^7 * 11 * 911 * 5381 * 30665025071 |
| early | 10 | 5^5 * 113 * 936119 * 252668090209 |
| early | 11 | 5^5 * 458487448269492360151 |
| early | 12 | 5^6 * 11 * 37 * 47 * 1439 * 504787 * 112138303 |

Section 4 reduces the exponent of five to one for the first seven rows
and to two for the last row. Enumerate all signed divisors of each
refined bound that are five modulo eight. Each is eliminated by a
complete four-coordinate coefficient recurrence orbit modulo a prime.
The recurrence is the frozen all-offset quartic

```math
X_{k+4}=-11X_{k+3}-36X_{k+2}-2816X_{k+1}-65536X_k.
```

Every actual scanned prime and its period are saved, including scans
that eliminate nothing. Every excluding state and target change is
saved. All eight final target sets are empty. The arithmetic controls
at k=0,...,32 are separate from these all-k proofs.

The refined bounds have 170 signed divisor targets in total. Exactly
24 complete excluding orbits with 256 states eliminate all of them.

All prime factors have exact primality certificates. Leaves at most
1000 are checked by trial division. For a larger claimed prime N, the
certificate completely factors N-1 into already certified primes q and
provides a witness w satisfying

```math
w^{N-1}\equiv1\pmod N,\qquad
\gcd(w^{(N-1)/q}-1,N)=1\quad\text{for every }q\mid N-1.
```

For any prime divisor p of N these conditions force the order of w
modulo p to be N-1. Thus N-1 divides p-1, forcing p>=N and N prime.
This includes the 69-bit prime 458487448269492360151. Its primality is
not inferred from a probable-prime test or a factoring program's label.
The package saves 39 nonleaf certificates, all independently verified.

## 7. A genuine obstruction to C-only sieving

Before applying the new five-adic restriction, the old bound had 470
signed divisor targets across these eight lines. Seven lines closed
under the unchanged scan budget. In the early direction at h=12, all
94 odd primes below 500 left exactly the single target C=125.

This is not just a weak choice of primes. Backward continuation of the
quartic recurrence gives the exact value

```math
k=-7:\qquad(C,D)=(125,27650).
```

The certificate saves all pairs from k=-7 through k=3 and verifies every
recurrence step. Since the recurrence determinant is a power of two,
it is invertible modulo every odd modulus. Every backward state lies
on the same finite cycle as the initial forward state. Therefore the
value 125 occurs in the complete C-orbit modulo *every odd modulus*.
No C-only complete-orbit sieve can eliminate it, regardless of how far
the prime budget is enlarged.

The negative index is outside the original domain and supplies no new
family. Moreover, 125 does not divide 27650. A complete paired (C,D)
orbit modulo125 has period125 and no simultaneous zero. This eliminates
the target. It is also a concrete instance of Section 4: early h=12 is
not 22 modulo25, so any integer center has `v5(C)<=2`, excluding 125.

## 8. Discovery routes, limitations, and reproduction

Factoring the fixed discriminant first suggested a splitting restriction.
Discarding its exceptional prime factors without checking them would be
invalid; the norm-square obstruction in Section 3 handles them. An
initial full coordinate cycle modulo3299 had 906950 states. It was
unnecessary: the unique projective root and one Euler test give a
uniform proof without that large cycle, which is not a final dependency.

The mod5,25,125 joint tables had previously been reconnaissance. Their
20-zero counts alone did not bound `v5(C)` uniformly. Recording the
exact residue classes turns them into the conditional all-offset bounds
above. No claim about a fourth or arbitrarily deep joint table is made.

Conversely, looking for a uniform bound on `v5(V)` is now disproved by
the all-level unique-lift theorem. The two valuations concern different
quantities and must not be conflated. The coefficient-only survivor at
h=12 also illustrates why raising a scan cap can be mathematically
futile; the correct additional condition is divisibility of D by C.

Discovery used the system factoring program to propose integer factors
and factors of N-1. The final scripts do not invoke it, require network
access, or depend on temporary discovery files. Every factor and prime
claim is checked exactly by the saved certificates.

The final budgets remain odd primes below500, at most1000000 recurrence
transitions per modulus, and fixed offset controls h=9,...,12. Complete
joint quotients stop at modulus125. Five-adic lift controls stop at
exponent8; their all-level extension is proved separately. No larger
integer search rectangle, GPU search, or base-1634 trajectory extension
was performed.

Run from the repository root:

```sh
python3 scripts/joint_offset_arithmetic.py
python3 scripts/joint_offset_arithmetic_validate.py
```

The independent checker uses matrix evaluation for every modular-table
entry, original joint recurrences for exact line controls, separate
modular-power and orbit implementations, and a bottom-up primality
proof verifier. It checks the frozen frontier checkpoint and its 735
non-overview bindings before writing its new validation report.
