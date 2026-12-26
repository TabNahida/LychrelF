# Three infinite exclusions for joint core-loop insertions

**English** · [简体中文](joint-core-insertions.zh-CN.md) · [Topic index](topics.md)

## 1. Result and remaining parameter region

Use the two-anchor construction in
[the new-core excursion proof](new_core_excursions.md): n extra
`00001100` loops are inserted at depth two of the base-52866 backbone,
and m extra `11110000` loops at depth seven. The original early loop
and final even-center edge remain present. Its exact center residual is

```math
R(n,m,b)={C_{n,m}b+D_{n,m}\over262144\,4^{n+m}}.
```

This note proves, for every integer base and without a repetition cap:

* At **m=1**, no nonnegative n has an integer center.
* At **m=2**, no nonnegative n has an integer center.
* At **n=2**, no nonnegative m has an integer center.

These conclusions concern a necessary center equation, so they exclude
legal accepting cores on these entire slices before any digit bounds
need to be checked. They do not assert that all joint insertions fail.

Together with the previously proved coordinate-axis exclusions and
the strip `n=1 mod3`, any additional accepting pair would have to satisfy

```math
n\ge3,\qquad m\ge3,\qquad n\equiv0\text{ or }2\pmod3,
\qquad b\equiv n\pmod3.\qquad\text{(1)}
```

These are only necessary conditions. The known zero-insertion pair
`(n,m,b)=(0,0,52866)` remains separate. No new ordinary Lychrel family
or all-base exclusion is claimed.

The proof also gives an exact determinant and norm reduction for every
n,m. Their constants genuinely vary with n, but they have simple
recurrences and never degenerate. This provides a reusable arithmetic
test for further fixed-n slices.

## 2. Exact recurrences and a three-coordinate representation

The source proves the following recurrences at all indices, not by
fitting the initial rectangle:

```math
\begin{aligned}
X_{n+3,m}&=-3X_{n+2,m}+12X_{n+1,m}+64X_{n,m},\\
X_{n,m+2}&=-7X_{n,m+1}-16X_{n,m},
\end{aligned}\qquad\text{(2)}
```

for either X=C or X=D. The six initial pairs are

| n | m=0 | m=1 |
| ---: | --- | --- |
| 0 | (-11,581526) | (99709,-2121594) |
| 1 | (85629,1855366) | (1100613,-4822538) |
| 2 | (1044293,11085302) | (-1880755,-37405210) |

Each initial C is five modulo eight. Both recurrences preserve a
constant sequence modulo eight, since their coefficient sums are one
modulo eight. Induction first in n and then in m proves

```math
C_{n,m}\equiv5\pmod8\quad(n,m\ge0).\qquad\text{(3)}
```

In particular C is always odd and nonzero. An integer center requires
`C[n,m]` to divide `D[n,m]`; a vanished denominator or an identically
zero center functional is not an omitted case.

Put S=4^n and introduce integer sequences

```math
a_0=0,\quad b_0=1,\qquad
a_{n+1}=b_n-7a_n,\quad b_{n+1}=-16a_n.\qquad\text{(4)}
```

Here b_n is a recurrence coordinate, not the numeral base b.
For `H=[[-3,-2],[2,-4]]`, the identity `H^2+7H+16I=0` gives
`H^n=a_n H+b_n I`. Taking determinants yields

```math
b_n^2-7a_nb_n+16a_n^2=16^n=S^2.\qquad\text{(5)}
```

In coordinates `(S,a_n,b_n)`, the four first-column forms are

| Coefficient | S | a_n | b_n |
| --- | ---: | ---: | ---: |
| C[n,0] | 27392 | -23939 | -27403 |
| D[n,0] | 556288 | -369786 | 25238 |
| C[n,1] | 123648 | 606021 | -23939 |
| D[n,1] | -1751808 | 2184694 | -369786 |

All three coordinates obey the cubic in (2): its characteristic
polynomial is `(x-4)(x^2+7x+16)`. Checking the three initial values
therefore proves these four representations at every n.

## 3. Uniform determinant and norm reduction

For a fixed n define

```math
\begin{aligned}
W_n&=C_{n,0}D_{n,1}-C_{n,1}D_{n,0},\\
Q_n&=C_{n,1}^2+7C_{n,0}C_{n,1}+16C_{n,0}^2.
\end{aligned}
```

The terminal transfer matrix is `T=[[0,1],[-16,-7]]`. Its determinant
is 16, and it scales the form `16x^2+7xy+y^2` by 16. Hence, for
every n,m,

```math
\begin{aligned}
C_{n,m}D_{n,m+1}-C_{n,m+1}D_{n,m}&=16^m W_n,\\
C_{n,m+1}^2+7C_{n,m}C_{n,m+1}+16C_{n,m}^2&=16^m Q_n.
\end{aligned}\qquad\text{(6)}
```

Expanding the forms in Section 2 and using (5) gives

```math
\begin{aligned}
W_n&=2^{20}S w_n,&
w_n&=-101120S-180835a_n+45845b_n,\\
Q_n&=2^{21}S q_n,&
q_n&=32512S+106985a_n-27775b_n.
\end{aligned}\qquad\text{(7)}
```

For transparency, the unscaled quadratic coefficients in the order
`S^2,S*a,S*b,a^2,a*b,b^2` are

```text
W: -116769423360, -189619240960, 48071966720,
    171798691840, -75161927680, 10737418240.
Q:  51002736640, 224363806720, -58248396800,
    274877906944, -120259084288, 17179869184.
```

The last three coefficients in each row are a multiple of
`16a^2-7ab+b^2`, so (5) reduces them exactly to (7). This is a
polynomial identity, not a recurrence guessed from a determinant list.
The normalized w and q themselves obey the original cubic, with
initial triples

```text
w: -55275, -585315, -1085595;
q:   4737,  237033,   215697.
```

Neither invariant degenerates. The positive form in (5) has matrix
`G=[[16,-7/2],[-7/2,1]]` and inverse
`G^-1=(1/15)*[[4,14],[14,64]]`. Its dual norm gives

```math
\begin{aligned}
|-180835a+45845b|^2&\le2212495360S^2,\\
|106985a-27775b|^2&\le796917760S^2.
\end{aligned}
```

The exact strict margins are

```text
101120^2 - 2212495360 = 8012759040 > 0;
 32512^2 -  796917760 =  260112384 > 0.
```

Since S is positive, (7) proves `w_n<0` and `q_n>0` for every n.

If C divides D at any pair n,m, the first identity in (6), oddness
of C, and the power-of-two factors in (7) imply the finite divisor bound

```math
\boxed{C_{n,m}\mid w_n.}\qquad\text{(8)}
```

For any odd prime p dividing C, the second identity also requires
`2q_n` to be a square or zero modulo p: the remaining factor in
`16^m Q_n` is a square power of two. A prime factor of w_n with a
nonresidue value of `2q_n` can therefore be removed entirely from
the possible C divisors.

This is an all-n reduction to a finite target set at each specified n.
It is not a fixed finite target set valid independently of n, and no
efficient integer-factorization claim is made.

## 4. The entire slice n=2 is excluded

At n=2 the initial pairs are the last row of the table. Direct exact
evaluation gives

```math
W_2=-2^{24}\,3\,5\,7^3\,211,\qquad
Q_2=2^{25}\,3\,71899.\qquad\text{(9)}
```

Both initial C values are two modulo three; the terminal recurrence
preserves that constant residue. Thus three cannot divide C.
If seven divided C, the second identity in (6) would require a square
congruent to `5*16^m mod7`. But `5^3=6 mod7`, so this is impossible.
If 211 divided C, it would require a square congruent to
`195*16^m mod211`, impossible because `195^105=210 mod211`.
Both moduli are prime, and `16^m` is a nonzero square in each field.

Equation (8) now leaves `C|5`. Combined with (3), the only signed
divisor is C=5. The complete state orbit of `(C_m,C_(m+1))` modulo
17 is

```text
(0,6), (6,9), (9,11), (11,0),
(0,11), (11,8), (8,6), (6,0), then (0,6).
```

No first coordinate is five. Closure of the full recurrence state
proves this exclusion for all m, not merely the eight displayed indices.
There is therefore no integer center at n=2 for any m>=0.

## 5. The entire slice m=1 is excluded

Now vary n with exactly one extra terminal loop. Insertions at early
depth one and depth two give identical full carry words, since the
original backbone already has an early self-loop between them. For
the conic calculation use depth one, whose centered initial coefficient
matrix is

```math
F=\begin{pmatrix}-17/240&1/120\\11/120&17/60\end{pmatrix},\qquad
F^{-1}=\begin{pmatrix}-68/5&2/5\\22/5&17/5\end{pmatrix}.
```

Replaying the unchanged suffix with the one extra terminal loop gives
the center functional

```math
L(p,t,b)={-81343p\over65536}-{39589t\over32768}
             +{30401b-81281\over32768}.\qquad\text{(10)}
```

Its value at the early-loop fixed point
`f_A=(2(b-1)/15,8(b-1)/15)` is `(483b-6843)/4096`. Its `(p,t)` row
has dual norm one for `Q(u,v)=4u^2-2uv+4v^2`.

With E=4^n and the center normalization
`R=(Cb+D)/(1048576 E)`, put

```math
U=C-123648E,\qquad V=D+1751808E.
```

The row `(U,V)F^-1` is exactly `1048576 E ell M^n`, where ell is
the `(p,t)` row of (10) and M is the linear part of the early loop.
Preservation of the dual norm, followed by expansion and cancellation
of a common nonzero factor, gives the all-index conic

```math
38C^2-29CD+8D^2-60199680CE+31614720DE
       +30554251264000E^2=0.\qquad\text{(11)}
```

Its constant coefficient factors as

```math
30554251264000=2^{16}\,5^3\,3729767,
```

where 3729767 is prime. If C divides D, oddness gives
`C|5^3*3729767`. Moreover `v_5(C)<=2`: if 125 divided both C and D,
the quadratic terms in (11) would have valuation at least six, and
the mixed terms at least four, because their coefficients each have
valuation one. The constant term has valuation exactly three, since
E is a power of four. It could not be cancelled.

Consequently `C|25*3729767`. Listing its signed divisors and using
`C=5 mod8` leaves exactly

```math
C\in\{5,-18648835\}.\qquad\text{(12)}
```

The initial C triple is `(99709,1100613,-1880755)`. Modulo 19 its
complete cubic-state orbit is

```text
(16,0,17), (0,17,4), (17,4,2),
(4,2,9), (2,9,6), (9,6,9),
(6,9,13), (9,13,16), (13,16,0), then (16,0,17).
```

The targets in (12) have residues five and seven. Neither appears
among the first coordinates. Thus m=1 has no integer center for any
nonnegative n. No infinite-index hitting assumption is used.

## 6. The entire slice m=2 is excluded

The same centered-prefix calculation works with two extra terminal
loops. Its independently replayed suffix functional is

```math
L(p,t,b)={85673p\over262144}+{239699t\over131072}
                    +{-174295b+238615\over131072}.
```

Its dual norm is one and its fixed-point value is
`(-5093b+13133)/16384`. The normalization is now
`R=(Cb+D)/(4194304 E)`. Thus the two centered numerators are
`U=C+1303808E` and `V=D-3362048E`, giving the conic

```math
38C^2-29CD+8D^2+196588800CE-91603200DE
                  +268400307404800E^2=0.\qquad\text{(13)}
```

The constant factors as `2^16*5^2*47*97*35933`, with all four odd
factors prime. Its 5-adic valuation is two, and each mixed coefficient
also has valuation two. If 25 divided both C and D, every nonconstant
term would have valuation at least four, contradicting (13). Hence
an integer center forces `C|5*47*97*35933`. The eight signed divisors
with residue five modulo eight are

```text
-163818547, -1688851, -22795, -235, 5, 485, 35933, 3485501.
```

The initial coefficient pairs are

```text
(-697787,5546742), (-9074355,4071910), (-3543403,84471638).
```

Complete cubic-state orbits modulo 17, 19, and 23 have lengths eight,
nine, and eleven. The report saves every state, every closing equality,
and all target occurrences. They eliminate the targets as follows:

| Modulus | Targets excluded at this step |
| ---: | --- |
| 17 | -1688851, 5, 3485501 |
| 19 | -163818547, -22795, -235, 35933 |
| 23 | 485 |

Every candidate is absent from at least one complete orbit. This proves
that m=2 has no integer center for any nonnegative n. The proof does not
assume that the target cannot appear at a large untested index.

## 7. Discovery, failed simplifications, and limits

Reusing the old terminal Wronskian constant for a changed early count
fails immediately: W_0 is `-57960038400`, whereas W_1 is
`-2454989045760`. Even removing their compulsory power-of-two factors
leaves different odd factors. The common linear part of the two loops
does not make this an invariant of both insertion parameters.

The determinant and norm were first inspected for n=0 through 8, the
same n range already present in the old finite joint square. Their
factorizations suggested the n=2 slice. Other inspected rows have
prime factors not removed by the norm nonresidue condition, so that
condition alone is not a general joint-exclusion proof. The polynomial
reduction in Section 3 supplies the all-index structure behind the
observed values.

For m=1, excluding the large prime 3729767 by a long closed orbit was
initially considered but is unnecessary. The 5-adic bound and residue modulo eight
already leave only two target integers. A nine-state orbit modulo 19
excludes both. For n=2, the norm removes the primes seven and 211,
after which the eight-state orbit modulo 17 suffices. Applying the same
conic reduction to m=2 requires three small closed orbits rather than
a large-prime orbit or an enlarged two-dimensional grid.

Modular reconnaissance considered the odd primes from three through 97
listed in the report. Its per-modulus transition caps were 100,000 for
n=2 and 10,000 for either fixed-m slice. The decisive proof orbits have
eight, nine, or eleven states. Primality and factorization statements used in the proof
are checked exactly; the largest primality check is trial division of
3729767 through its integer square root, 1931.

The new finite controls run through index 64 on each proved slice and
on the determinant/norm formulas. They are arithmetic transcription
controls only. No larger joint rectangle, new base search, core-width
search, or ordinary reverse-and-add trajectory was run. No claim is
made for the remaining region (1) beyond its necessary conditions.

## 8. Reproduction and independent validation

```bash
python3 scripts/joint_core_insertions.py
python3 scripts/joint_core_insertions_validate.py
```

The producer binds the frozen source recurrence, its validation, and
the new proof. The independent validator imports no producer arithmetic.
It reconstructs both fixed-m suffixes from the original carry columns, derives
their conics with rational coefficient arithmetic, checks the determinant
and norm operator identities, verifies all five complete modular orbits,
and independently reproduces the finite recurrence controls. It also
checks the integer factorizations, primality conditions, divisor lists,
nonresidue powers, and strict norm margins supporting the all-index
arguments.
