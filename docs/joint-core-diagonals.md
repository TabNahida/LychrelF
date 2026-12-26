# Every positive joint diagonal is excluded

**English** · [简体中文](joint-core-diagonals.zh-CN.md) · [Topic index](topics.md)

## 1. Statement and scope

Keep the two-anchor insertion family of
[joint-core-insertions.md](joint-core-insertions.md): n additional early
`00001100` loops and m additional terminal `11110000` loops on the
base-52866 backbone. Its center residual is

```math
R(n,m,B)=\frac{C_{n,m}B+D_{n,m}}{262144\,4^{n+m}}.
```

The letter B denotes the numeral base in this note; b_n below is a
recurrence coordinate. The following statement has no repetition cap:

> For every n=m>0, no integer B solves the center equation. At n=m=0,
> its unique integer solution is the known base B=52866.

This is a necessary-center exclusion and therefore does not need digit
inequalities for the excluded cases. The origin is the previously
validated accepting backbone. This does not construct a new ordinary
Lychrel family, classify all bases, or exclude all joint insertions.
Together with the earlier results, any additional accepting pair must
lie in the still unresolved off-diagonal region

```math
n,m\ge3,\quad n\ne m,\quad n\equiv0\text{ or }2\pmod3,
\quad B\equiv n\pmod3.
```

The proof consists of a uniform integer divisor bound, ten complete
finite modular orbits, and an all-index 3-adic lifting argument. Finite
integer controls accompany these ingredients but do not establish the
infinite conclusion.

## 2. Exact diagonal representation

The inherited joint coefficient recurrences, for either X=C or X=D,
are

```math
X_{n+3,m}=-3X_{n+2,m}+12X_{n+1,m}+64X_{n,m},\qquad
X_{n,m+2}=-7X_{n,m+1}-16X_{n,m}.
```

Their initial rectangle is

| n | m=0 | m=1 |
| ---: | --- | --- |
| 0 | (-11,581526) | (99709,-2121594) |
| 1 | (85629,1855366) | (1100613,-4822538) |
| 2 | (1044293,11085302) | (-1880755,-37405210) |

All C are five modulo eight: the initial rectangle has that residue,
and each recurrence's coefficient sum is one modulo eight. Thus C is
always odd and nonzero. Modulo three the same recurrences prove,
independently of m,

| n modulo 3 | C modulo 3 | D modulo 3 |
| ---: | ---: | ---: |
| 0 | 1 | 0 |
| 1 | 0 | 1 |
| 2 | 2 | 2 |

An integer center requires C to divide D. Hence n=1 modulo three is
excluded and, in every remaining case, C is coprime to three.

Set S=4^n and

```math
a_0=0,\quad b_0=1,\qquad a_{n+1}=b_n-7a_n,
\quad b_{n+1}=-16a_n.
```

For H=[[-3,-2],[2,-4]], its quadratic identity gives
`H^n=a_n H+b_n I`. Taking determinants proves the exact conic

```math
b_n^2-7a_nb_n+16a_n^2=S^2.\qquad\text{(1)}
```

The four inherited coefficient forms in coordinates (S,a_n,b_n) are

```text
C[n,0] = (  27392,  -23939,  -27403)
D[n,0] = ( 556288, -369786,   25238)
C[n,1] = ( 123648,  606021,  -23939)
D[n,1] = (-1751808,2184694, -369786).
```

They satisfy the n-recurrence because its characteristic polynomial is
`(x-4)(x^2+7x+16)`, and the three initial values fix each form uniquely.
The m-recurrence gives

```math
X_{n,m}=a_m X_{n,1}+b_m X_{n,0}.
```

Consequently, on the entire diagonal and in the quadratic coordinate
order `(S^2, S*a, S*b, a^2, a*b, b^2)`, the coefficient rows are

```text
ell_C = (0,  123648,  27392,  606021,  -47878, -27403)
ell_D = (0,-1751808, 556288, 2184694, -739572,  25238).
```

These coordinates have initial vector v_0=(1,0,1,0,0,1)^T and transfer

```text
T = [16,   0,  0,   0,   0, 0]
    [ 0, -28,  4,   0,   0, 0]
    [ 0, -64,  0,   0,   0, 0]
    [ 0,   0,  0,  49, -14, 1]
    [ 0,   0,  0, 112, -16, 0]
    [ 0,   0,  0, 256,   0, 0].
```

Writing P(x)=(x^2-17x+256)(x^2+28x+256), exact matrix
multiplication verifies `ell_C P(T)=ell_D P(T)=0`. It follows that,
for all n, either diagonal coefficient obeys

```math
X_{n+4}=-11X_{n+3}-36X_{n+2}-2816X_{n+1}-65536X_n.\qquad\text{(2)}
```

This is an operator identity, not a fit to initial data. The first
four diagonal pairs are

```text
(-11,581526), (1100613,-4822538),
(-3543403,84471638), (596746981,249913014).
```

## 3. Elimination without a variable denominator

Suppose an integer center exists and abbreviate C=C[n,n], D=D[n,n].
Then C divides D. Work in Z/|C|Z, where S is a unit because C is odd,
and put x=a_n/S, y=b_n/S. If |C|=1 the divisor conclusion below is
already automatic. Equation (1) becomes

```math
y^2-7xy+16x^2-1=0.
```

Divide C and D by the unit S^2, and use the conic to eliminate y^2.
The two resulting congruences are

```math
u(x)y+v(x)=0,\qquad w(x)y+z(x)=0,
```

where

```math
\begin{aligned}
u(x)&=27392-239699x,\\
v(x)&=-27403+123648x+1044469x^2,\\
w(x)&=556288-562906x,\\
z(x)&=25238-1751808x+1780886x^2.
\end{aligned}
```

Do not divide by u: it need not be a unit modulo C. Instead use

```math
F=wv-uz,\qquad G=v^2+7xvu+16x^2u^2-u^2.
```

F vanishes by the two linear equations. To see G vanish, multiply the
conic by u^2 and substitute uy=-v. All of this works modulo composite
C as well as modulo primes. The resulting coefficient arrays, in
ascending powers of x, are

```text
F = (-15935279360, 138244259840, 42734714880, -161061273600)
G = (602745, 1100656896, -17716740096, 40988835840, 257698037760).
```

Since C is odd and coprime to three, f=F/256 and g=G/3 also vanish:

```text
f = (-62247185, 540016640, 166932480, -629145600)
g = (200915, 366885632, -5905580032, 13662945280, 85899345920).
```

An exact integer polynomial identity is

```math
A(x)f(x)+B(x)g(x)=K,\qquad\text{(3)}
```

with low-first coefficients

```text
A = (-370840579010483659045013296,
     -593802666837293107731809643008,
      4250644798311069602611194101760,
     15623916874584492232470408724480)
B = (-100191391846157397984167521195,
       -17431521909012940684690225920,
       114432984921273136468289126400)
K = 2953828634401979648062848442678335
  = 3 * 5 * 7^3 * 11 * 13 * 19^2 * 419^2 * 195161 * 18016391^2.
```

The producer derives (3) by rational polynomial Euclid followed by
clearing denominators. The independent checker only multiplies the
integer polynomials and verifies every coefficient. It also verifies
the displayed prime factorization by trial division and multiplication.
Equation (3) implies C divides K; coprimality with three gives

```math
C\mid K_0=984609544800659882687616147559445=K/3.\qquad\text{(4)}
```

This bound is independent of n. Exactly 864 signed divisors of K_0
are five modulo eight, and all of them are saved in the certificate.

## 4. Ten complete orbits leave only C=-11

For each modulus below, start (2) from its first four C values, evolve
the entire four-coordinate state, and stop only at its initial state.
Every state before closure is distinct. A target is excluded if its
residue is absent from the first coordinate anywhere on a full orbit.
The certificate stores every state and every target removed at each
stage; the independent checker verifies all transitions and closure.

| Modulus | Complete period | Targets remaining |
| ---: | ---: | ---: |
| 7 | 12 | 216 |
| 13 | 21 | 108 |
| 17 | 8 | 62 |
| 19 | 9 | 42 |
| 23 | 11 | 17 |
| 31 | 15 | 9 |
| 43 | 77 | 7 |
| 47 | 23 | 4 |
| 53 | 13 | 2 |
| 61 | 30 | 1 |

There are 219 saved states. The final target is -11. Closure of each
full recurrence state makes these exclusions valid for all n, not
only the saved small periods. No step combines unrelated modular
indices as if they were the same index: absent residues alone eliminate
targets, which is a necessary test at every index.

## 5. The remaining target occurs only at the origin

Direct multiplication of the six-coordinate transfer gives

```math
T^3=I+3L,
```

where

```text
L = [1365,      0,     0,     0,      0,    0]
    [   0,  -2539,   704,     0,      0,    0]
    [   0, -11264,  2389,     0,      0,    0]
    [   0,      0,     0,  4720,  -2618,  363]
    [   0,      0,     0, 20944, -10251, 1232]
    [   0,      0,     0, 92928, -39424, 4181].
```

The projected first derivative is the 3-adic unit

```math
\ell_C L v_0=198915664\equiv1\pmod3.\qquad\text{(5)}
```

Here is the lifting lemma with its needed hypotheses. Let p be an odd
prime, L an integer matrix, ell an integer row, and v an integer
column. If ell L v is not divisible by p, then for every positive k,

```math
v_p\bigl(\ell((I+pL)^k-I)v\bigr)=1+v_p(k).\qquad\text{(6)}
```

Indeed the binomial sum has first term pk ell L v of precisely that
valuation. For j>=2, use
`j*binom(k,j)=k*binom(k-1,j-1)` to get
`v_p(binom(k,j))>=v_p(k)-v_p(j)`. Since p is odd,
`j-v_p(j)>=2` for every j>=2. Every higher term therefore has valuation
at least v_p(k)+2 and cannot cancel the first term. Zero higher terms
pose no exception. The argument is finite for each integer k and does
not assume an unproved analytic extension.

Modulo three, C_n takes residues (1,0,2) by n modulo three. Thus
C_n=-11 can occur only for n=3k. For k>0 apply (6), (5), and T^3:

```math
v_3(C_{3k}+11)=1+v_3(k)=v_3(3k).
```

For n not divisible by three, C_n+11 is already a unit modulo three.
Combining the two cases gives the useful exact statement

```math
\boxed{v_3(C_{n,n}+11)=v_3(n)\quad\text{for every }n>0.}\qquad\text{(7)}
```

The right side is finite, so C_n+11 never vanishes at a positive
index. At n=0 it does vanish, and the center equation is
`-11 B+581526=0`, giving B=52866. This finishes the diagonal proof.

## 6. Discovery history, failed shortcuts, and reproducibility

The first elimination attempt used the raw resultant of F and G:

```text
Res(F,G) =
-1811701450800944970660149279137110460137596343769442987210311100006400000.
```

Its odd part after removal of factors of three has factorization
`5^5 * 7^4 * 11 * 13 * 19^2 * 419^2 * 195161 * 18016391^2`.
This route is valid but unnecessarily large: it leaves 3240 signed
modulo-eight targets and needs an additional modulus 83, of period 41,
to leave -11. Replacing the resultant with the explicit normalized
Bezout identity removes unnecessary prime powers and reduces the
final certificate to 864 targets and 219 orbit states. The raw
resultant is recorded as discovery history; the proof relies on (3).

Several tempting shortcuts are deliberately not used. Solving for y
by dividing by u would lose nonunit cases. A finite diagonal scan
could not exclude a later hit of -11. A positive target bound by
itself does not imply eventual growth of |C_n|, because oscillatory
recurrences can have cancellation. Finally a fitted fourth-order
recurrence would not establish its all-index validity; the row
operator identities above do.

The exploratory modular scan considered increasing odd primes below
500 with a cap of 1,000,000 transitions per modulus and stopped once
only -11 remained (83 for the raw-resultant target set, 61 after
normalization). Every retained proof orbit closes well below the cap.
The final producer records every actually visited prime and its
period. Exact integer controls cover n=0 through 64. The independent
checker rebuilds diagonal values from the original two joint
recurrences, replays carry columns at small indices, checks all
polynomial and matrix identities, enumerates the divisor set, and
verifies every saved full modular orbit. Its finite controls of (7)
are separate from the lifting proof. No larger joint rectangle was
searched, no GPU search was run, and the base-1634 trajectory was not
extended.

From the repository root:

```sh
python3 scripts/joint_core_diagonals.py
python3 scripts/joint_core_diagonals_validate.py
```

Outputs are `results/joint_core_diagonals.json` and
`results/joint_core_diagonals_validation.json`. Source hashes bind the
inherited package, this proof, and the producer; the validator also
binds itself and the frozen backbone source.
