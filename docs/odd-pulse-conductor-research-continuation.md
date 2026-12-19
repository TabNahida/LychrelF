# Conductor compensation, antipodal extinction regions, and short-orbit obstructions

## Abstract

We study the remaining first-site carry pulse in a necessary inverse-prefix
relation for retained-width auxiliary reverse-and-add in odd bases. Keeping
the primitive conductor in an imprimitive character expansion improves the
formal-memory estimate to `8 sqrt(N)(1+ln N)(2+ln N)+3`. A valuation-filtered
exceptional-gap bound then proves extinction for every qualifying even-root
instance with `N>=2^28`, including every earlier boundary history.

For either root parity, a larger three-column fatal interval uses the exact
seed-memory residue modulo four. Its four modular-coordinate copies form
an antipodally symmetric union. Exactly half the full-orbit hits occur in
the critical half-orbit, so the encounter estimate loses no additional time
Fourier logarithm. The resulting global sufficient condition, for
`N>=2^44`, is `L>(200/3)sqrt(N)(1+ln N)+50/3`; the simpler
`L>=N/1024` also suffices. A separate refinement, together with an archived
complete base case, proves extinction for every positive qualifying power
`N=6661^k`, `k=1 modulo four`.

The short-orbit gap remains substantial. Two freely concatenable branches
give positive exponential word growth in the zero-memory limiting language.
Their complete cycles fail antipodality, but a separate antipodal survivor
shows that symmetry and denominator coprimality alone are insufficient.
Actual odd-root membership supplies a signed-coset packing restriction with
a logarithmic-squared lower bound on orbit length, which is still too weak
for uniform extinction. All these statements concern a specified auxiliary
prefix relation; none proves a new ordinary Lychrel seed.

This standalone continuation states the objects, proof dependencies,
intermediate estimates, rejected shortcuts, and remaining gap. The
[preceding character paper](odd-pulse-character-research-continuation.md)
is preserved as a historical checkpoint. No claim of mathematical novelty
is made.

## 1. Objects, qualification, and the meaning of extinction

Ordinary reverse-and-add in base b is `T_b(n)=n+reverse_b(n)`, using a
canonical representation. A Lychrel seed never reaches a palindrome; a
palindromic initial seed already succeeds at step zero. Long finite
survival alone does not establish this property.

Here the auxiliary map retains a word of width n, including leading zeros.
Writing R_n for width-n reversal, define

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

The extra addition and domain condition distinguish Q_b from T_b. The
present argument uses a necessary finite-prefix relation for Q_b, whose
paths may lack a realizable finite center.

A radial digit is a sum of two digits equally far from the outside. A raw
row `(a,d,e,f,p)` has four Boolean carries and `0<=p<b`. For radial output
y, radial input x, and next row `(A,D,E,F,p')`, the column equations are

    u=x+a-b*A,              v=x+D-b*d,
    low=u+v+e-b*E,          p'=u+v+F-b*f,
    y=p+low.

Every intermediate digit belongs to `[0,b-1]`, and `0<=x<=2b-2`. The
exterior roots are `(0,0,1,0,0)` and `(0,0,1,1,1)`. Reading V and emitting
U on a length-L path from an exterior root defines `U in Pre(V)`, with
unrestricted terminal carries. A stationary radial word S has a root-return
path with x=y in every column.

Put

    b=2m+1, N=4m+9=2b+7, g=-2,
    L=ord_N(g), P=L/2, J=P-2.

A qualifying reference is stationary-positive, has exactly two critical
sites, and satisfies `v2(b+5)=2`. The frozen stationary classification gives
`m>=27`, `m=3 modulo four`, `gcd(N,15)=1`, `g^P=-1`, and `P=2 modulo four`.
Its modular coordinate obeys `w'=g*w`; its root is 5/2 and its critical
coordinates are -3/4 and 3/4, with fractions interpreted modulo N. Positivity
excludes 5 from the signed powers of two. Raw stationary legality is part
of qualification, rather than an inference from an isolated congruence.

Orient the first critical coordinate as -3/4 at relative phase zero. The
remaining first-site length-one pulse has the incoming superset at phase two

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

After the exact inner-row reduction, the outer row reads `C_t` or `C_t+m`
through the required interior half-arc. We prove that this whole incoming
superset becomes empty. An overapproximation is sufficient: equality with
the actual root-reachable frontier is not required.

There is a compulsory signed-root visit at `7<=t<=P-4`. The labels
*even-root* and *odd-root* refer to this relative phase parity, not to the
parity of the base, which is odd throughout. For an even visit, survival
through the preceding and root columns requires `|s_t|>=m-4`.

The frozen [reset composition](odd-two-critical-reset.md) shows that
extinction by J-1 forces the third normalized reset at the second critical
boundary i2-2. A complete local exclusion then gives
`Pre^3(P_(0,1))=empty` and rules out fourth avoiding chains
`W4 -> W3 -> W2 -> P -> S`, with P different from S, in this same necessary
L-pair relation. These are the consequences of each extinction theorem
below. They are not unrestricted all-width entry or termination results.

## 2. Exact memory with all boundary histories retained

Write the stationary row as `(c,d,r)` and its next high carry as D. Its
ordinary classes decode as follows:

| Class | (c,d) | Modular coordinate w |
| --- | --- | --- |
| A | (0,0) | r+2m+6 |
| B | (0,1) | r+2m+7 |
| C | (1,0) | r+2 |
| D | (1,1) | r+3 |

For an outer raw row set `rho=p+e-f`; for an edge set `z=E-f`. The exact
column law is

    rho+rho'=y+(2m+2)z,
    y=C+eta*m, eta in {0,1}.

Only exceptional normalized values -1 and `2m+1` permit a nonzero switch.
Ordinary boundary values 0 and 2m remain legal. Along every actual path
there are odd integer annotations s and h such that

    2rho=2r+s+h*m, s_2=1, h_2=-3,
    s'=-s+2epsilon+4z,
    h'=2K+2eta-h+4z.

At even phase `(K,epsilon)=(1-3d,1-2d)`; at odd phase it is
`(d-1,c+D-1)`. Set every switch to zero to define the formal memory s^0
from the same initial value. Then

    s_t=s_t^0+4Z_t,
    Z_t=sum_(j=2)^(t-1) (-1)^(t-1-j)z_j.

At every even phase the critical seed also imposes

    s_t-2d_t=3 modulo four.                         (1)

The corrections are multiples of four, so (1) survives every previous
exceptional contact. These annotations are necessary laws for actual raw
paths; arbitrary switch sequences do not thereby become realizable.

Two arithmetic facts will be used repeatedly. Each prime-power local order
of 2 or -2 has two-adic valuation exactly two. Every prime factor of N is
at least thirteen, and `L<N/3`. For a prime power the latter follows from
positivity and a proper subgroup of odd index at least three; for at least
two distinct primes it follows from the common factor four in local orders,
giving the stronger bound `L<N/4`. These statements need no large-modulus
enumeration.

## 3. Keeping the conductor removes the power loss

Let a nonprincipal character chi modulo N be induced by a primitive
character psi of conductor q>1. Let R be the product of primes dividing N
but absent from q, and r their number. The inherited primitive Gauss/Fourier
argument proves

    |sum_(a=1)^M psi(a)|<=sqrt(q)(1+ln q).

Imprimitive inclusion-exclusion has exactly the form

    sum_(a=1)^M chi(a)
      =sum_(d|R) mu(d)psi(d)sum_(v=1)^floor(M/d) psi(v).

The tempting loss is to replace sqrt(q) by sqrt(N) and then multiply by
`2^r`. Instead qR divides N, and every prime in R exceeds four, so

    4^r q<=qR<=N,
    2^r sqrt(q)<=sqrt(N).

Thus, for every nonprincipal character including even ones,

    |sum_(a=1)^M chi(a)|<=sqrt(N)(1+ln N).          (2)

A difference of prefixes bounds a single interval sum by
`B_I=2sqrt(N)(1+ln N)`. The principal character is handled separately.

For the parity function `f_N(x)=2*(canonical x modulo two)-1`, even
characters have zero complete sum. Odd characters have complete sum
`-2chi(2)sum_(a=1)^((N-1)/2)chi(a)`, of magnitude at most twice (2).
Normalized subgroup-extension averaging preserves the bound. The incomplete
time interval contributes Fourier l1 norm at most `2+ln P`, and the memory
cocycle contributes a factor four and at most three constant units. Hence

    |s_t^0|<=8sqrt(N)(1+ln N)(2+ln N)+3.           (3)

This improves the older `16N^(3/4)(1+ln N)(2+ln N)+3` estimate for every
qualifying composite modulus. A principal conductor of one is not part of
the nonprincipal argument. The [full derivation](odd-pulse-conductor-refinement.md)
and [independent review](odd-pulse-conductor-refinement-review.md) record all
normalizations and rational constants.

## 4. Valuation-filtered gaps and the even-root theorem

For k not divisible by four, the local-order condition implies
`gcd(2^k-1,N)=1`. Otherwise write `k=4*2^a*h`, h odd. At every prime power,
write its order as 4u, u odd. Divisibility of `2^k-1` is equivalent to
`u|h`, which is equivalent to `2^(2h)=-1`. Consequently

    gcd(2^k-1,N)=gcd(2^(2h)+1,N).

This is an equality of full gcds, including prime-power exponents. Since
five divides `2^(2h)+1` but is coprime to N, define

    B_k=1,                         if 4 does not divide k;
    B_k=(2^(2h)+1)/5,               if k=4*2^a*h with h odd;
    U_K=sum_(k=2)^K (28k+21)B_k.

The existing gap-counting theorem then gives, for n=t-2,

    |Z_t|<=1+U_K+floor(n/(K+1)).                    (4)

It retains ordinary contacts inside exceptional gaps. Two exact values are
`U_23=130970` and `U_43=56976822`. The hypotheses cannot be removed:
N=17, k=8 violates the gcd identity; N=5, k=4 violates removal of five.

For explicit constants, the first five Taylor terms of exp(7/10) sum to
`482921/240000>2`; hence `ln2<7/10`. The function
`x^(-1/2)(1+ln x)(2+ln x)` decreases for ln x>=8. At `N>=2^28`, (3)
has coefficient below `2781/12800`. Since `n<P<N/6`, using K=23 in
(4) gives

    |s_t|<(2781/12800+1/36)N+7+4U_23.

The gap below the necessary even-root survival magnitude `(N-25)/4` is

    (571/115200)N-2095573/4>0,

because the coefficient exceeds 1/256 and the constant is below `2^20`.
Every qualifying even-root instance with `N>=2^28` is therefore empty
by `t+1<=J-1`. No exhaustion of the remaining smaller even-root moduli is
asserted.

For later use, the same argument with K=43 gives, at `N>=2^52`,

    |s_t|<N/4096+7+4U_43+N/66<m/16               (5)

throughout the half-arc for either root parity. The exact coefficient
margin is `31/135168`, and the constant to dominate is `14586066889/64`.
The encounter argument below is independent of the parity of the root.

## 5. A larger three-column fatal interval

Suppose |s|<=S, `m>=9S+24`, and the reference is A or C at an even phase
t, with its next three states in the usable interior reference segment.
The [expanded local theorem](odd-pulse-robust-interval-union.md) proves
extinction by t+3 whenever

    (7m+S-6)/16<=r<=(11m-S-8)/16.                  (6)

For B and D, use the complemented value 2m-r. Here is the essential
elimination, including the otherwise dangerous endpoint histories.

The lift and source range leave only heights `h in {-1,1,3}`. Write the
first pair `(c,0)`. In the lower reference case `2r+c<=m-2`, the next
three classes are B,D,C. Define

    a=(3m-4r-2c-s)/2,
    B=(-m+8r+4c+s+4)/2,
    G=(7m-16r-8c-s-10)/2.

The first candidate target values reduce to a and a+m with
`2<=a<=m-1`. The second reduce to B with `m+2<=B<=2m-1`. The final
differences are G and G-m, both at most -2 by (6), so neither is legal.

In the upper case `2r+c>=m`, the next two classes are A,A. Put

    alpha=(5m+2-4r-2c-s)/2,
    beta=(8r-5m+4c+s-4)/2,
    gamma=(15m+6-16r-8c-s-2D3)/2.

The possible first targets are alpha and alpha-m, both interior, with
`m+2<=alpha<=2m-1`. The second values from alpha are beta and beta-m.
Crucially, (1) makes beta even: the difference -1, which would exchange
to the exceptional value `2m+1`, is impossible. The remaining beta lies
in `[0,m-2]`, including the ordinary boundary zero. Inequality (6) gives
`gamma>=2m+2`, killing its third differences gamma and gamma+m.

The extra alpha-m branch can come from initial h=3. Source legality
imposes `2r+s<=m+2`, which yields
`gamma-m>=(5m-9S-20)/2>=2m+2`. It also dies. Discarding h=3 near r=m/2
would have been unjustified; retaining it is part of the proof. The missing
reference threshold `2r+c=m-1` has no ordinary successor, and the endpoint
`2r+c=m` has a subsequent noninterior state, so neither invalidates this
interior-segment statement.

The modulo-four information is necessary. With m=443, S=27, r=275, and
the inadmissible seed residue s=17, the actual local raw path has normalized
values `505 -> 550 -> 887 -> 228` and outputs 1055,549,1115. It survives
by the exceptional difference -1. This is a counterexample to dropping
(1), not a counterexample to seed extinction.

## 6. Antipodality turns a full-orbit count into a half-orbit identity

Set S=m/16; m>=55 ensures the local size condition. Let l and u be the
integer endpoints in (6). In modular coordinates form

    I_C=[l+2,u+2], I_A=[l+2m+6,u+2m+6],
    F=I_C union I_A union (-I_C) union (-I_A) modulo N.

The four intervals are disjoint, do not wrap through zero, and are
antipodally symmetric. Their total size is at least `(31N-855)/128`.
If U_F counts units in F, interval inclusion-exclusion gives

    U_F/phi(N)>=|F|/N-4*2^omega(N)/phi(N).

For every prime power factor, `phi(p^e)>=2sqrt(p^e)`. Multiplying and
retaining the prime-factor contribution yields

    U_F/phi(N)>=31/128-855/(128N)-4/sqrt(N).       (7)

Let K=<4>, of order P. Since `4^(P/2)=-1` and F=-F, the hit indicator
on any coset cK repeats after P/2 indices. Exactly half the full-period
hits occur in any consecutive half-period. No assumption about time
equidistribution is involved.

The full-period character expansion has principal term `P U_F/phi(N)`;
normalized nonprincipal extensions contribute at most `4B_I`. Dividing
by two, the first P/2 even-phase points therefore have at least

    (L/4)U_F/phi(N)-2B_I

hits. Their phases are 2,4,...,P, with coordinates `-3*4^j`. Usable starts
stop at P-6. Of the last three points, phase P is critical D with r=m,
and phase P-2 is A with r=(m-3)/4; both are outside F. At most one hit
is lost. Thus a sufficient condition is

    (L/4)U_F/phi(N)>4sqrt(N)(1+ln N)+1.            (8)

At `N>=2^52`, (7) exceeds 6/25, while (5) supplies the memory budget.
Combining (5)-(8) proves extinction for either parity whenever

    N>=2^52,
    L>(200/3)sqrt(N)(1+ln N)+50/3.                (9)

The factor `2+ln N` needed for arbitrary time prefixes has disappeared
from the encounter condition. It remains in formal memory (3). This
distinction is why the symmetric union strengthens the orbit-length
threshold without claiming a stronger memory cancellation theorem.

### Lowering the memory cutoff to 2^44

The [cutoff composition](odd-pulse-antipodal-cutoff.md) improves (9) further
by choosing K=51 in (4). Its exact mass is `U_51=1108095590`. At
`N>=2^44`, monotonicity and `ln2<7/10` bound the formal coefficient by
`8*(159/5)*(164/5)/2^22=6519/3276800`. Thus every actual memory satisfies

    |s_t|<(6519/3276800+1/78)N+7+4U_51.

The difference below m/16 is

    (104159/127795200)N-283672471497/64,

which at `N=2^44` is `618138337458553/62400>0` and increases thereafter.
This proves the memory budget without any lower bound on L. At this same
cutoff, the density (7) is already greater than 6/25. Therefore (9) holds
with `N>=2^44` in place of `N>=2^52`.

For a convenient relative-order statement, impose `L>=N/1024`. The
usable-hit lower bound then exceeds

    [6/(25*4096)-4*(159/5)/2^22]N-1
      =(741/26214400)N-1>0

at and above `2^44`. This proves the headline either-parity theorem. Its
[independent review](odd-pulse-antipodal-cutoff-review.md) checks the
composition and all constants separately from the local interval theorem.
Increasing the gap cutoff to 52 or replacing 1024 by 2048 in these same
coarse estimates fails the respective margin at the cutoff. Those failed
estimates are retained as controls, not interpreted as survival examples.

## 7. Close the entire qualifying 6661-power family

The [family refinement](odd-pulse-refined-family-extinction.md) proves,
independently of the new conductor estimate, extinction for every

    N=6661^k, b=(N-7)/2, k>=1, k=1 modulo four.

The prime 6661 has order 2220 for -2, nonzero lifting coefficient 1751,
and `(-2)^1560=3/5 modulo 6661`. Also `5^2220=5312!=1 modulo 6661`.
These frozen arithmetic certificates give qualifying odd-root references
of length `L=2220*6661^(k-1)` at every stated exponent.

Because the prime order exceeds 64, all gcds `gcd(2^j-1,N)` for
`2<=j<=64` equal one. The exact gap mass is consequently 59535. Retaining
`omega(N)=1` in the older character estimate gives formal memory
`16sqrt(N)(1+ln N)(2+ln N)+3`. At `N>=2^60`, exact rational comparisons
prove actual memory below m/16 and force a visit to the older narrow A
interval. Since `6661>2^12`, every qualifying k>=5 is covered analytically.
In particular k=5 and k=9 need no huge reference-orbit enumeration.

The only remaining positive exponent is k=1. Its archived complete
incoming-superset certificate has b=3327, m=1663, L=2220, P=1110, and
absolute critical phases 449 and 1559. After complementing the first
critical site, the seed is at absolute boundary 451 and first becomes
empty at 462: relative phase 13, well before J-1=1107. The independent
archived validation checks the complete seed and every layer. Combining
this finite theorem with the analytic range proves all qualifying
exponents. Historical evidence is imported at fixed hashes, not replayed
or extrapolated. The [family review](odd-pulse-refined-family-review.md)
checks this bridge separately.

## 8. Why a purely local symbolic argument is still insufficient

Drop constants divided by m and set s/m to zero in the interior model.
For u=r/m the reference map is

    T(u)=2(1+floor(u))-2u, 0<u<2.

The four open half-unit cells have legal height sets `{1,3}`, `{-1,1}`,
`{-1,1}`, `{-3,-1}`. For phase parity p and d=floor(u), set K=1-3d
at even phase and K=d-1 at odd phase. The occupancy update is

    H'={2K+2eta-h : h in H, eta in {0,1}} intersect G_target.

At even phase, domain `1<u<3/2`, and occupancy `{-1,1}`, there are two
full six-column returns with inverse maps `(v+80)/64` and `(v+64)/64`.
Their cells are respectively `2,2,2,3,0,2,2` and `2,3,0,3,0,2,2`; every
listed occupancy is nonempty. The inverse images are disjoint and preserve
`[64/63,80/63]`. Arbitrary concatenations therefore give at least `2^q`
surviving itineraries of length 6q in this formal limiting model.

For a periodic q-branch word, let V have base-64 digits 5 and 4 for the
two branches. Its return value is `u=16V/(64^q-1)`, and the modular-limit
denominator is `(64^q-1)/gcd(V,64^q-1)`. These full cycles never visit
cell 1 but do visit cell 2. Complementation exchanges the two, so they
cannot be complete qualifying antipodal reference cycles. This does not
exclude finite shadowing blocks or survival over just the required half-arc.

Antipodality alone also fails as a complete explanation. A separate
twelve-column formal survivor has u-values with numerators
`8,10,6,14,24,4,18,16,20,12,2,22` over thirteen, starting at odd phase.
Values six steps apart sum to two, and the occupancy cycle closes. Its
denominator is coprime to fifteen. However N=13 is not five modulo sixteen,
its group contains 5, and `3/5=11` is outside <4> modulo thirteen. It is
therefore not a qualifying actual root. The [symbolic derivation](odd-pulse-short-orbit-symbolic-obstructions.md)
and [review](odd-pulse-short-orbit-symbolic-review.md) distinguish these
formal constructions from seed-reachable finite-base paths.

## 9. Actual root arithmetic gives packing, but not enough packing

For an actual odd-root instance, `-1 in K` and `3/5 in K`, where K=<4>
has size P. Suppose `2*4^A*5^B<N`, with A,B nonnegative integers. The
positive integers

    4^a*3^b*5^(B-b), 0<=a<=A, 0<=b<=B,

are distinct by unique factorization, all below N/2, and all belong to the
coset `5^B K` modulo N. Their negatives belong to the same coset. Neither
equal-sign nor opposite-sign collisions are possible, so

    P>=2(A+1)(B+1).                               (10)

Taking `R=floor(sqrt(P/2))` proves `N<=2*20^R`: otherwise A=B=R in
(10) would imply `P>=2(R+1)^2>P`. A weighted improvement retains every
pair `(a,b)` for which `2*4^a*3^b*5^(B-b)<N`, giving twice their count
as a lower bound for P. At N=6661, B=3, this gives 28 instead of the
rectangular 24, while the actual P is 1110.

The packing yields only a logarithmic-squared necessary order scale. The
analytic encounter condition requires a square-root scale with a logarithm.
No argument in this continuation bridges the two. Raising an actual root
relation `3*4^j=epsilon*5` to h=P/2 also gives

    N divides gcd(4^h+1, (-1)^j*3^h-epsilon*5^h),

but displaying this gcd does not bound its growth. A future proof must
force a fatal visit or exploit seed-reachable history in the remaining
short arithmetic orbits.

### A finite-cover attempt and its exact obstructions

The [cover-attempt note](odd-pulse-short-orbit-cover-attempt.md) makes the
tempting purely geometric replacement precise. The finite fatal union
divided by N is contained in

    [113,175]/1024 union [337,399]/1024
    union [625,687]/1024 union [849,911]/1024.

Modulo seventeen, K={1,4,13,16} contains -1 and 3/5, but the coset
`-3K=3K=5K={3,5,12,14}` misses this limiting union. Its closest margin
is 97/17408. This has the wrong P parity and modulus congruence, so it
only obstructs a weakened abstract invariant-coset claim.

There is also an unbounded family `N_q=17*4^q+5`, q>=2, with the correct
modulus congruence. Both numerator sequences `a*4^j modN_q`, a=3,5,
avoid the finite fatal union for `0<=j<=2q-2`. Before j=q their normalized
values are below 5/68. Thereafter, writing j=q+r, the identity

    a*4^(q+r)/N_q=a*4^r/17-5a*4^r/(17N_q)

places them within 25/4624 of the modulus-seventeen coset, less than its
97/17408 clearance. This proves arbitrarily long simultaneous avoiding
prefixes, not just selected numerical examples.

Nevertheless N_q=1 modulo twelve and N_q=2 or 3 modulo five give
Jacobi symbols (3/N_q)=1 and (5/N_q)=-1. Their ratio therefore cannot
lie in <4>, whose elements are unit squares. The family fails actual
odd-root membership at every q. These two obstructions separate same-orbit
membership from period parity; neither satisfies all required hypotheses.
The [independent review](odd-pulse-short-orbit-cover-review.md) checks the
unbounded avoidance and exclusion arguments. A successful short-orbit
proof still needs the global arithmetic condition that these weakened
arguments omit.

## 10. Verification and outstanding scope

The topic companions use exact integer or rational arithmetic for their
new constants, modular identities, affine intervals, and packing controls.
The robust-interval controls include 22,072 parameter cases, 710,752
complete raw sources, and 1,420,584 edges, with initial exceptional rows
and intermediate ordinary boundary targets retained. These finite checks
support implementation and endpoint review; the unbounded theorems are
the written arguments, not extrapolations from those counts.

Every new proof package is independently reviewed before final integration.
The [integration audit](odd-pulse-conductor-integration-audit.md) records
the reviews, exact source bindings, and inherited evidence. Only overview
documents change among the frozen baseline files. Earlier tests, broad
scans, and expensive tail replays are preserved without rerun.

The unresolved claims are uniform coverage of all remaining qualifying
moduli and short odd-root orbits, unrestricted auxiliary termination, and
ordinary Lychrel existence. Extinction by J-1 also does not imply that an
earlier local root window is unreachable: a path may enter it and die
later. The present continuation proves stronger global exclusion classes
while preserving that logical distinction.
