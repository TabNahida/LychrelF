# Fixed-offset joint insertions: a uniform reduction and four exclusions

**English** · [简体中文](joint-core-offsets.zh-CN.md) · [Topic index](topics.md)

## 1. Results and exact scope

Use the two-anchor carry-core family in
[joint-core-insertions.md](joint-core-insertions.md), whose necessary
center equation in numeral base B is

```math
C_{n,m}B+D_{n,m}=0,\qquad n,m\ge0.
```

For each nonnegative offset h, consider both directions

```math
\mathcal T_h:(n,m)=(k,k+h),\qquad
\mathcal E_h:(n,m)=(k+h,k),\qquad k\ge0.
```

This note proves two different statements.

1. **Every fixed offset has a finite arithmetic reduction.** For either
   direction and every h>=0, explicit integer polynomials F_h,G_h have
   nonzero resultant R_h. Any integer center on that line satisfies
   `C[n,m] | R_h`. Removing factors of two and three is valid. R_h
   depends on h but is independent of k. Thus every individual line has
   a finite, computable coefficient target set, without an assumption
   that the elimination polynomials are coprime.
2. **The four lines with h=1 or h=2 have no integer center at any k>=0.**
   Explicit smaller Bezout constants and complete modular orbits
   eliminate every candidate on those lines.

Combined with the diagonal theorem in
[joint-core-diagonals.md](joint-core-diagonals.md) and the earlier axis
and slice results, every additional accepting joint pair would have to
satisfy

```math
n,m\ge3,\qquad |n-m|\ge3,\qquad n\equiv0\text{ or }2\pmod3,
\qquad B\equiv n\pmod3.\qquad\text{(1)}
```

These are necessary conditions only. The known origin (0,0,52866)
remains valid. The all-offset reduction does not classify all offsets:
factoring large R_h may be costly, and modular target elimination is
not proved to terminate for arbitrary h. No new ordinary Lychrel
family is asserted.

## 2. Common coordinates and exact offset transfers

The joint coefficients have the inherited recurrences

```math
X_{n+3,m}=-3X_{n+2,m}+12X_{n+1,m}+64X_{n,m},\qquad
X_{n,m+2}=-7X_{n,m+1}-16X_{n,m}.
```

Their six initial pairs are

```text
n=0: (-11,581526),        (99709,-2121594)
n=1: (85629,1855366),     (1100613,-4822538)
n=2: (1044293,11085302),  (-1880755,-37405210).
```

In every pair C is five modulo eight; both recurrences preserve that
residue. Independently of m, the residues of (C,D) modulo three are
(1,0), (0,1), (2,2) as n runs through residues 0,1,2. In particular an
integer center has C odd, nonzero, and coprime to three. These claims
follow by induction from the initial rectangle, not from a bounded
search.

For the running index k, put S=4^k and

```math
a_0=0,\quad b_0=1,\quad a_{k+1}=b_k-7a_k,
\quad b_{k+1}=-16a_k.
```

Here b_k is not the numeral base. The column v=(S,a_k,b_k)^T evolves by

```math
U=\begin{pmatrix}4&0&0\\0&-7&1\\0&-16&0\end{pmatrix},
```

and its conic identity is

```math
b_k^2-7a_kb_k+16a_k^2=S^2.\qquad\text{(2)}
```

For H=[[-3,-2],[2,-4]], `H^k=a_k H+b_k I`; taking determinants proves
(2). The four initial coefficient forms, represented as rows on v,
are

```text
c0 = (  27392,  -23939,  -27403)
d0 = ( 556288, -369786,   25238)
c1 = ( 123648,  606021,  -23939)
d1 = (-1751808,2184694, -369786).
```

Let F_0 be the pair of 2-by-3 matrices whose rows are (c0,d0) and
(c1,d1), respectively. Define shifted form pairs (A_h,B_h) in each
direction by

```math
\begin{aligned}
\mathcal T:&\quad (A_0,B_0)=F_0,\qquad
(A_{h+1},B_{h+1})=(B_h,-16A_h-7B_h),\\
\mathcal E:&\quad (A_0,B_0)=F_0,\qquad
(A_{h+1},B_{h+1})=(A_hU,B_hU).
\end{aligned}\qquad\text{(3)}
```

For either X=C or X=D, take the corresponding rows r0,r1 of A_h,B_h.
Then the coefficient on its entire offset line is

```math
X_h(k)=a_k(r1\,v)+b_k(r0\,v).\qquad\text{(4)}
```

For the terminal direction this is the m-recurrence based at m=h;
for the early direction it is the same recurrence with n=k+h. Thus
(4) is exact for every h and k.

The six quadratic coordinates

```math
q_k=(S^2,Sa_k,Sb_k,a_k^2,a_kb_k,b_k^2)^T
```

have initial column q_0=(1,0,1,0,0,1)^T and transfer

```text
T = [16,   0,  0,   0,   0, 0]
    [ 0, -28,  4,   0,   0, 0]
    [ 0, -64,  0,   0,   0, 0]
    [ 0,   0,  0,  49, -14, 1]
    [ 0,   0,  0, 112, -16, 0]
    [ 0,   0,  0, 256,   0, 0].
```

Formula (4) gives its coefficient row explicitly as

```math
\ell_h=(0,r1_0,r0_0,r1_1,r1_2+r0_1,r0_2).\qquad\text{(5)}
```

Both C and D satisfy the same fourth-order recurrence at every fixed
h in both directions:

```math
X_h(k+4)=-11X_h(k+3)-36X_h(k+2)-2816X_h(k+1)-65536X_h(k).\qquad\text{(6)}
```

Here is an operator proof valid for arbitrary h. Set
`P(x)=(x^2-17x+256)(x^2+28x+256)`. Exact multiplication gives
`ell_h P(T)=0` for terminal h=0,1 and early h=0,1,2, for both rows.
By (3), terminal rows satisfy the second-order recurrence in h and
early rows satisfy the cubic recurrence with polynomial
`(x-4)(x^2+7x+16)`, since U satisfies that polynomial. The vanishing
therefore propagates to every h. The validator checks these seed row
identities and the matrix polynomial for U. This avoids extrapolating
(6) from a fitted initial sequence.

## 3. General elimination with no unsafe division

Fix a direction and h, and write c,d for its six-coordinate rows. If
an integer center exists, C divides D. Since C is odd, S is a unit
modulo |C|. Normalize x=a_k/S and y=b_k/S. The case |C|=1 already
satisfies every divisor bound and may be separated. Equation (2) is

```math
y^2-7xy+16x^2-1=0.
```

Reduce c and d on this conic, dividing only by S^2, to obtain

```math
u(x)y+v(x)=0,\qquad w(x)y+z(x)=0\pmod C,
```

where the coefficient arrays in ascending powers of x are

```math
\begin{aligned}
u&=(c_2,c_4+7c_5),& v&=(c_0+c_5,c_1,c_3-16c_5),\\
w&=(d_2,d_4+7d_5),& z&=(d_0+d_5,d_1,d_3-16d_5).
\end{aligned}\qquad\text{(7)}
```

Construct the integer polynomials

```math
F_h=wv-uz,\qquad
G_h=v^2+7xvu+(16x^2-1)u^2.\qquad\text{(8)}
```

F_h vanishes by the two linear equations; G_h is the conic multiplied
by u^2 with uy=-v substituted. There is no division by u, which could
be a nonunit modulo composite C. Both polynomials vanish at x modulo
C. They have degrees at most three and four, respectively.

Let R_h be their 7-by-7 Sylvester determinant, using degrees three
and four. Once R_h is proved nonzero, the adjugate identity for the
Sylvester matrix gives integer polynomials A,B with
`A F_h+B G_h=R_h`, up to a harmless sign according to matrix convention.
Evaluating modulo C gives

```math
C\mid R_h.\qquad\text{(9)}
```

This implication holds over the composite residue ring. The factor
of R_h supported on primes two and three may be removed, because any
integer center has C coprime to six. This gives a finite signed divisor
set after imposing C=5 modulo eight.

## 4. All offsets are nondegenerate: a complete modulo-17 proof

The theorem that R_h is never zero is stronger than checking a finite
list of offsets. It rests on the periodic coefficient transfers (3),
not on repeated numerical success.

The terminal 2-by-2 transfer W=[[0,1],[-16,-7]] and the early U satisfy

```math
W^8=I\pmod{17},\qquad U^8=I\pmod{17}.
```

Both complete form-pair orbits start from F_0, have eight distinct
states, and return to F_0. Therefore, in each direction, the complete
integer coefficient arrays of F_h and G_h modulo 17 depend only on
h modulo eight. All 16 states and their polynomial arrays are saved.

In every state the leading coefficient of F is either 5 or 12, and
that of G is either 9 or 8. Thus reduction modulo 17 preserves both
degrees. The Sylvester determinant is nonzero in every state (the
explicit residue table is in the appendix below).

For clarity, the passage to Q is as follows. A Sylvester determinant
is an integer polynomial in the coefficients, so reduction of the
integer determinant R_h equals the determinant of the reduced matrix.
The latter is nonzero by the complete offset cycle. Consequently
R_h is a nonzero integer for every h. Over Q, with degrees three and
four, a zero resultant is equivalent to a nonconstant common factor.
Therefore F_h and G_h are coprime in Q[x] for all h. There is no appeal
to a possibly degree-losing reduction of an unknown common factor.
The verified leading coefficients also rule out that pitfall directly.

This proves the all-offset finite reduction in Section 1. As a further
necessary condition, no integer center anywhere in the joint family
can have 17 dividing C: every pair lies on one of these offset lines,
and (9) would contradict R_h being a unit modulo 17. The result does
not give a single h-independent divisor bound.

## 5. Four complete exclusions

For h=1,2 the producer applies rational polynomial Euclid to normalized
versions f=F/d_F, g=G/d_G. These divisors contain only two and three,
so they are units modulo C for every integer center. It clears the
Euclidean denominators to obtain explicit integer identities

```math
A_h f_h+B_h g_h=K_h.
```

The independent checker does not run that Euclidean implementation:
it multiplies the saved integer polynomials and checks every
coefficient of the identity. The appendix gives the normalized
polynomials, multipliers, and constants. Complete prime factorizations
are checked by trial division, including the largest prime 5075669933.

| Direction | h | d_F | d_G | Positive bound after removing 2,3 | Targets C=5 mod8 |
| --- | ---: | ---: | ---: | --- | ---: |
| terminal | 1 | 256 | 1 | 33372993075205005518720947264201032818365 | 162 |
| terminal | 2 | 256 | 1 | 1352575780280871223259713435336230066912875 | 1080 |
| early | 1 | 1024 | 1 | 33523587555873473022101460618138490650933755 | 486 |
| early | 2 | 4096 | 1 | 640076642038542221188451032694517493875211652525 | 648 |

For every candidate C, at least one complete orbit of (6) has no first
coordinate congruent to it. Each saved orbit closes on the initial
four-coordinate state; all its states are distinct before closure.
The following compact records list modulus, period, and remaining
target count after sequential elimination:

```text
terminal h=1:
 (13,21,120), (17,8,42), (19,9,15), (23,11,13), (31,15,7),
 (47,23,4), (53,13,2), (61,30,1), (83,41,0).
terminal h=2:
 (7,12,540), (17,8,169), (19,9,50), (23,11,18), (31,15,6),
 (43,77,4), (47,23,2), (53,13,0).
early h=1:
 (7,12,162), (13,21,123), (17,8,57), (19,9,20), (23,11,8),
 (31,15,4), (53,13,0).
early h=2:
 (7,12,324), (17,8,103), (19,9,37), (23,11,18), (31,15,9),
 (47,23,3), (53,13,1), (61,30,0).
```

The four proof counts are 171,168,89,121 states, for 549 total states
across 32 complete orbits. Every initial target is eliminated; no
remaining-target lifting lemma is needed here. Absence from an entire
orbit is an all-k obstruction and requires no synchronization of
indices between different moduli.

## 6. Failed routes, budgets, and reproducibility

The first route to a universal offset result tried primes 7,11,13.
Each single prime leaves some offset classes with zero Sylvester
determinant, so none alone proves all-offset coprimality. The complete
coefficient periods are 12,30,42 respectively, in both directions.
The certificate preserves their full states and determinant residues.
Modulo seven, every early-direction offset is inconclusive. Such a
zero residue does not establish an actual common factor over Q; it
only prevents that modulus from certifying nonzero R_h. Modulo 17
covers every offset, so combining larger residue-class covers is
unnecessary.

A conditional theorem saying "if F_h and G_h are coprime" would leave
an unresolved hypothesis at each new offset. The complete modulo-17
argument removes that hypothesis. Conversely the all-offset nonzero
resultant theorem does not prove all offsets fail: nonzero resultants
may have coefficient targets attained by the recurrence. An infinite
sequence of individually finite target sets is not a single finite
search. No argument from eventual magnitude growth is used, since
oscillatory recurrences can have cancellation.

Exploration used only h=1,2 for full target elimination, along with
complete offset cycles modulo 7,11,13,17 for the structural theorem.
The offset-cycle cap was 100000 transitions. For each of the four
coefficient problems, increasing odd primes below 1000 were considered
with a cap of 1000000 transitions per modulus, stopping once all
targets were eliminated. The certificate records every visited prime
and period, including those that removed no targets. All retained
orbits close far below the caps. Separate exact controls cover k=0
through 64 and are not the all-index proof.

The independent validator reconstructs the initial carry columns,
both offset transformations, the common quartic recurrence, every
Sylvester determinant modulo 17 and at failed moduli, all four integer
Bezout identities and factorizations, the complete signed divisor sets,
and all 549 modular states. It rebuilds finite controls from the two
original joint recurrences and checks the 673 non-overview bindings
of the frozen nondegeneracy checkpoint. No old proof or result is
rewritten. There is no larger joint rectangle, GPU run, or extension
of the base-1634 trajectory in this package.

Run from the repository root:

```sh
python3 scripts/joint_core_offsets.py
python3 scripts/joint_core_offsets_validate.py
```

The two JSON outputs are `results/joint_core_offsets.json` and
`results/joint_core_offsets_validation.json`.

## Appendix A. Modulo-17 determinant residues

| h modulo 8 | Terminal resultant | Early resultant |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 12 | 9 |
| 2 | 16 | 15 |
| 3 | 16 | 7 |
| 4 | 1 | 1 |
| 5 | 12 | 9 |
| 6 | 16 | 15 |
| 7 | 16 | 7 |

All residues are in {1,...,16}. Full form states and polynomial arrays
are in the certificate and independently reconstructed by the checker.

## Appendix B. Explicit Bezout identities

Every polynomial coefficient list below is ordered from constant to
highest power. Each displayed identity is A*f+B*g=K.

### Terminal direction, h=1

```text
ell_C = (0, -1303808, 123648, -3859123, 1212042, -23939)
ell_D = (0, 3362048, -1751808, -9376282, 4369388, -369786)
f = (
    342421215,
    8640266240,
    2670919680,
    -10066329600
)
g = (
    -14715752183,
    -216589352704,
    -283467841536,
    655821373440,
    4123168604160
)
A = (
    -253983565966172399291835323756207,
    -362097253696836501074382818861568,
    593360526196828539717917911941120,
    5075079318799490893293968613703680
)
B = (
    -10445633052733463043695867440045,
    -3809693851808873010354229136640,
    12390330368162819563705978060800
)
K = 66745986150410011037441894528402065636730
  = 2 * 5 * 41^2 * 241^2 * 1777^2 * 840353 * 5075669933^2
```

### Terminal direction, h=2

```text
ell_C = (0, 7148288, -1303808, 17317525, -7718246, 606021)
ell_D = (0, 4494592, 3362048, 30678870, -18752564, 2184694)
f = (
    19085520335,
    138244259840,
    42734714880,
    -161061273600
)
g = (
    -1332653848423,
    -5931251281664,
    -4535485464576,
    10493141975040,
    65970697666560
)
A = (
    -121028943700773320404390142090587,
    -82866281507432899625985313542144,
    -4526799728103264262977780449280,
    1446847775052437181500071807549440
)
B = (
    -2748257659511172322889616586240,
    -1510141646301724030389029867520,
    3532343200811614212646659686400
)
K = 1352575780280871223259713435336230066912875
  = 5^3 * 7 * 11^4 * 1823^2 * 6691^2 * 62401 * 106639459^2
```

### Early direction, h=1

```text
ell_C = (0, 494592, 109568, -3859123, 1212042, -23939)
ell_D = (0, -7007232, 2225152, -9376282, 4369388, -369786)
f = (
    -12452345,
    2160066560,
    824094720,
    -2516582400
)
g = (
    -11432070903,
    -270921473024,
    -283467841536,
    1173608202240,
    4123168604160
)
A = (
    -329754298120620524991484239808587520,
    -311425273966529548533718186600384512,
    1410205781620535258839521383782809600,
    4942452389658494770036743915826053120
)
B = (
    -2573232227130690551388576950464285,
    -985769955593991906175046241162240,
    3016633538609921124290004831436800
)
K = 33523587555873473022101460618138490650933755
  = 5 * 7^2 * 1297^2 * 1733^2 * 5527^2 * 1431071^2 * 432918391
```

### Early direction, h=2

```text
ell_C = (0, 1978368, 438272, 17317525, -7718246, 606021)
ell_D = (0, -28028928, 8900608, 30678870, -18752564, 2184694)
f = (
    1083121375,
    8640266240,
    -8439582720,
    -10066329600
)
g = (
    175179106457,
    7304033079296,
    -4535485464576,
    -43354171637760,
    65970697666560
)
A = (
    737820086124697017849496507151435001856,
    93976590245312770875132815094998900736,
    -4975129697130734926896868527697570037760,
    7221460308889315925836794383236218224640
)
B = (
    -908053861928473475265839003611273675,
    888835509415308246833916375900180480,
    1101907395765581653722655392949862400
)
K = 640076642038542221188451032694517493875211652525
  = 5^2 * 7 * 227 * 1949 * 2909 * 11317^2 * 840841^2 * 177158119^2
```
