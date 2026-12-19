# Uniform pulse extinction at a lower cutoff and a complete bounded order classification

## Abstract

Every stationary-positive, two-critical, valuation-two odd-base reference
with N=2b+7>=2^28 has complete first-site pulse extinction by J-1 in
the necessary L-pair inverse-prefix relation. Both relative root parities
and all earlier boundary histories are included. This lowers the preceding
uniform cutoff 2^44 by a factor of 65536. The proof combines the existing
balanced orbit encounter with a new memory estimate: unit reference
coordinates remove a gcd loss from exceptional-gap counting; antipodality
removes all even time frequencies; primitive odd half-character sums admit
a sharper bound; and every exceptional gap consumes the same length budget.

Independently, a complete signed-gcd classification finds precisely nine
qualifying odd-root moduli with L<=8004, without a modulus ceiling. All
nine have short exact extinction certificates, also checked through their
complete raw frontiers. The smallest possible odd-root order is 1284,
attained only at N=57781; the smallest qualifying odd-root modulus is
6661. A new family N=109^a*4441^b, a,b>=1, a+2b=3 modulo four,
has extinction for every member.

These results concern a specified auxiliary prefix relation. They supply
its third normalized reset and exclude fourth avoiding chains. The
remaining smaller qualifying instances, other reference classes, all-width
entry, and unrestricted dynamics require further arguments. No new ordinary
Lychrel construction follows from this continuation; earlier constructions
in other bases remain valid.

## 1. Objects and the extinction problem

Ordinary reverse-and-add in base b is T_b(n)=n+reverse_b(n), using
canonical digits. A Lychrel seed never reaches a palindrome. The auxiliary
map here retains a word c of width n, including leading zeros. With R_n
denoting reversal at that width, define

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Its extra addition and domain condition distinguish Q_b from T_b. The
necessary inverse-prefix relation also leaves terminal carries unrestricted
and does not by itself realize a finite center.

A raw row (a,d,e,f,p) has Boolean carries and a pending digit 0<=p<b.
Reading radial sum x and emitting y while entering (A,D,E,F,p') gives

    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf, y=p+low,

with legal digits and 0<=x<=2b-2. A stationary reference is a root-return
path with x=y at each column. Qualifying references are stationary-positive,
have exactly two critical sites, and satisfy v2(b+5)=2. Write

    b=2m+1>=51, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

The frozen classification gives N=5 modulo sixteen, gcd(N,30)=1,
L=4 modulo eight, (-2)^P=-1, and L<N/3. Every prime divisor is
one modulo four and at least thirteen. Positivity excludes 5 from
G=<-2>, and critical membership requires 3/5 in G.

Orient the first critical site as A at relative phase zero. The complete
phase-two incoming pulse superset is

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

Here phase is an inward spatial coordinate, not a reverse-and-add
iteration. Removing the inner row leaves the outer row reading C_t or
C_t+m, with exact lifted memory s_t. Extinction means every path from
the complete superset dies by J-1. The relative signed-root visit has
either parity. For odd roots, the actual root relation gives
3/5 in K=<4>, hence 3K=5K. Also -1 belongs to K.

## 2. A general interface to the balanced orbit theorem

The [balanced orbit proof](odd-pulse-balanced-orbit-cover.md) establishes
an arithmetic encounter for N>1280, gcd(N,30)=1, and 3K=5K. Its
punctured fatal core is independent of any memory bound. Equal interval
counts for the two cosets combine with an integer graph potential to
exclude permanent avoidance by the orbit starting at 1/N.

The [general budget theorem](odd-pulse-budgeted-finite-bridge.md) isolates
the exact condition needed to transfer that encounter into extinction.
For a qualifying odd-root reference with N>1280, assume all actual
histories at every usable even start through P-6 satisfy |s_t|<=S.
With S>=1, it suffices that

    S<=min((N-328)/32,(N-105)/36).                       (1)

This implies the four inequalities

    N>=32S+328, N>=16S+252, N>=36S+105,
    3N>=16S+143.

For N>=2112 the minimum in (1) is (N-105)/36. The frozen terminal
audit remains essential: a hit through P-8 uses four columns, a hit at
P-6 uses three and ends at J-1, and P-4, P-2, P are excluded. Thus a
uniform memory estimate can now use the balanced encounter directly,
without a separate long-orbit distribution theorem or a split by L.

## 3. Unit coordinates remove the exceptional-gap gcd loss

Consecutive exceptional visits k columns apart satisfy

    4(2^k-1)w=A modulo N, |A|<=14k+10, k>=2.

The reference w is a unit. On the critical half-arc actual gap lengths
are below ord_N(2)=L. Put d=gcd(2^k-1,N)<N. Then d divides A,
and A=0 is impossible: its congruence would force N to divide 2^k-1.
There are at most 2 floor((14k+10)/d) nonzero right-hand sides, each
with at most d solutions. Hence at most 28k+20 coordinates can start
a gap of length k. The gcd cancels from this upper bound.

Because the reference does not repeat, the same count applies to gap
starts in any history. If E exceptional visits occur in n columns,
the simple separation into short and long gaps gives

    E<=1+V_K+floor(n/(K+1)),
    V_K=14K^2+34K-48, K>=1.                            (2)

The [first adaptive proof](odd-pulse-adaptive-memory-bound.md) uses this
to obtain a uniform O(n^(2/3)) correction estimate and cutoff 2^30.
It is retained as a complete intermediate argument.

Charging the length of short gaps as well improves (2). If e_k is the
number of gaps of length k, their total length is at most n and
e_k<=28k+20. Therefore

    E<=1+n/(K+1)+W_K,
    W_K=sum_(k=2)^K (1-k/(K+1))(28k+20)
       =(14/3)K^2+(58/3)K-48+48/(K+1).                 (3)

Unused lengths can be included even when K exceeds the actual horizon.
Ordinary boundary contacts within a gap remain allowed. The leading
optimized bound is 14(3n/28)^(2/3)+O(n^(1/3)), improving the leading
constant in (2) by 3^(-1/3). Neither upper bound asserts an attainable
event density. Nonunit references and complete order returns retain
explicit negative controls because they invalidate the exclusion of A=0.

## 4. Half-character sums and odd Fourier support

The formal memory s_t^0 is four times a partial canonical-parity sum
along powers of four, plus a term of magnitude at most three. Actual
memory satisfies s_t=s_t^0+4Z_t with |Z_t|<=E. Both terms must be
controlled; the formal path alone omits exceptional histories.

For an odd character chi modulo N induced by primitive psi of conductor q,
let R contain the primes of N absent from q. Oddness of N/(dq) for d|R
makes every imprimitive inclusion-exclusion prefix reduce to the same
primitive half-period. Thus the exact factorization is

    sum_(a=1)^((N-1)/2) chi(a)
      =sum_(a=1)^((q-1)/2) psi(a) * product_(p|R)(1-psi(p)).   (4)

The qualifying conductors satisfy q=1 modulo four and q>=13. Pairing
primitive odd Fourier frequencies h and q-h gives geometric-sum
magnitudes cot(pi*h/(2q)) at odd h and tan(pi*h/(2q)) at even h.
The bounds cot x<=1/x and tan x<=4x/pi for 0<x<=pi/4, with the
odd harmonic estimate, prove

    |sum_(a=1)^((q-1)/2) psi(a)|
      <sqrt(q)*[(8/25)ln q+109/300].                    (5)

All constants follow from finite rational bounds on pi and logarithms.
Conductor absorption, 2^omega(R)*sqrt(q)<=sqrt(N), transfers (5) to
chi with q replaced by N. This is specifically a half-sum estimate.

The parity sequence f_j on K obeys f_(j+P/2)=-f_j. Every even time
frequency, including zero, therefore vanishes exactly before any triangle
inequality. The normalized interval Fourier norm over the odd frequencies
is at most (2/pi)(1+ln(P/2)/2). Combining this with (4)-(5), the
complete parity-character identity, and the memory factor four gives

    |s_t^0|<(128/25)sqrt(N)*B(N)*(1+ln(N/12)/2)+3,
    B(N)=(8/25)ln N+109/300,                           (6)

where P<N/6. The [half-character supplement](odd-pulse-adaptive-memory-half-character.md)
retains the full pairing, the constant terms in the tangent sum, the
conductor argument, and the normalized Fourier reconstruction.

## 5. Uniform extinction from an exact rational margin

Combining (3) and (6), with n<P<N/6, proves for every K>=1

    |s_t|<(128/25)sqrt(N)*B(N)*(1+ln(N/12)/2)
              +7+4W_K+2N/(3(K+1)).                    (7)

At N0=2^28 use ln2<347/500 and ln12>49/20. The formal term divided
by N is strictly below 2342464219/120000000000. Its normalized
coefficient decreases for all N>=N0, as follows by differentiating its
explicit logarithmic expression.

Choose K=167. Then W_167=2799922/21 and the last coefficient in
(7) is 1/252. Subtracting the resulting bound from (N-105)/36 gives

    (3602750467/840000000000)N-14933195/28.

Its coefficient is positive and its value at N0 is exactly

    506943471155623/820312500 > 0.

Thus every actual history has |s_t|<(N-105)/36 for every N>=2^28.
For odd roots, (1) and the balanced encounter prove extinction by J-1.
For even roots, the compulsory signed-root window requires any survivor
to have |s_t|>=m-4=(N-25)/4. This is strictly larger than the proved
budget, since the difference is (2N-30)/9>0. That window also ends
by J-1. The same memory argument therefore covers both parities.

## 6. Exhaust all short odd-root orders without scanning moduli

Write L=4h with h odd. If 3/5=4^j, raising to h gives a single sign
sigma=(-1)^j modulo every prime-power factor. Therefore

    N divides gcd(4^h+1,3^h-sigma*5^h).                  (8)

The [bounded-order classification](odd-pulse-residual-arithmetic.md)
computes both signed gcds for every odd h<=2001, factors them completely,
enumerates all divisors, and checks exact order, full ratio membership,
positivity, and the modulus congruence. The computation is exhaustive
for L<=8004 without any bound on N. It contains 2002 gcd calculations,
527 nontrivial factorizations, and 335 congruence candidates.

Exactly nine moduli qualify. The direct four-column windows and the
independently reconstructed complete raw frontiers give:

| N | L | Sufficient four-column extinction phase | Exact raw first empty phase |
| ---: | ---: | ---: | ---: |
| 6661 | 2220 | 14 | 13 |
| 8389 | 2796 | 16 | 14 |
| 9829 | 1404 | 34 | 33 |
| 11701 | 2340 | 26 | 25 |
| 20101 | 6700 | 16 | 14 |
| 23269 | 7756 | 16 | 14 |
| 57781 | 1284 | 20 | 18 |
| 82021 | 5468 | 18 | 16 |
| 484069 | 6660 | 24 | 23 |

The raw bridge checks every target of every source/output pair, including
empty sets, from the complete phase-two superset. All 2440 edges and
2472 source/output sets are independently reconstructed. Boundary rows
are allowed by the inversion; their absence in these examples is verified
afterward. The sufficient window times need not equal the first empty
raw phase.

The list implies the global lower bound L>=1284 for qualifying odd roots,
with equality only at N=57781. It also gives a size corollary using
L<N/3: all qualifying odd-root N<=24012 are exactly
6661,8389,9829,11701,20101,23269. Thus the smallest qualifying
odd-root modulus is 6661. These implications require no additional scan.

## 7. An infinite family and a failed CRT shortcut

The same arithmetic work proves every member of

    N=109^a*4441^b, a,b>=1, a+2b=3 modulo four

is qualifying with odd relative root parity. The local orders are
36*109^(a-1) and 2220*4441^(b-1); their gcd is always 12. The
local logarithms of 3/5 lift from 28 modulo 36 and 1588 modulo 2220,
both 4 modulo 12. Generalized CRT supplies the global even logarithm.
Reduction modulo 109 excludes 5. The global order is
6660*109^(a-1)*4441^(b-1).

The family proof uses the already frozen 2^44 theorem and exact windows
for the only two members below it, (a,b)=(1,1) and (1,3). The latter
has N=9547041655189 and a phase-42 window proving extinction by 46.
This establishes the whole family independently of the new cutoff. Under
2^28, only the first member requires a finite bridge.

A common sign in (8) is insufficient. The retained counterexample
N=3597109=61*109*541 passes local ratio membership, synchronized
fourth-root signs, positivity, and exact order, but its logarithms
44 modulo 60 and 28 modulo 36 disagree modulo 12. Full CRT phase
compatibility remains necessary even after the sign checks.

## 8. Verification and the remaining range

The new analytic proofs have independent mathematical reviews and exact
rational and finite Fourier controls. The bounded-order classification is
independently reconstructed, including every factorization and candidate
disposition. The separate raw review independently checks complete edge
sets. The [integration audit](odd-pulse-residual-integration-audit.md)
binds those records and preserves the predecessor evidence.

The new checker is

```sh
python3 -B scripts/check_residual_pulse_checkpoint.py
```

Within the qualifying odd-root class, any still unresolved instance must
satisfy N<2^28 and L>8004. Since L=4 modulo eight and L<N/3,
this further implies L>=8012 and N>24036. Previously proved families
and individual cases remove additional instances. This is a constrained
finite range, not a completed enumeration of it.

Future work can improve the half-sum and event bounds, extend the signed-gcd
order classification, or connect the present necessary-prefix result to
all-width entry and finite centers. Ordinary Lychrel constructions from
this route still require that additional dynamical connection.
