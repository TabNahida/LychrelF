# Arithmetic support and finite fatal words for odd base pulse extinction

## Abstract

We study extinction of the first-site carry pulse in a necessary inverse-prefix
relation for an auxiliary reverse-and-add map. For qualifying odd-base
references, write N=2b+7 and L=ord_N(-2). A previously proved sufficient
condition is N>=2^44 and L>(200/3)sqrt(N)(1+ln N)+50/3. We derive eventual
extinction on every fixed finite prime support, including primes at which
order growth is delayed. Uniform weighted multiplicity conditions also cover
varying prime supports: exponents at least five times their lifting depth
suffice at N>=2^44, and three times suffice at N>=2^72.

Local fourth-root signatures impose a common phase at every prime divisor.
They exclude some products that pass all individual local membership tests
and yield a complete new odd-root extinction family, N=8389^k for positive
k=1 modulo four. In the short-orbit regime, a clearance lemma transfers
finite fatal words from a limiting height automaton to exact raw dynamics.
A direct four-column calculation enlarges the fatal region while retaining
the ordinary boundary and every previous exceptional-carry history.

An explicit infinite family of two different cosets avoids the older
three-column region despite satisfying positivity and odd antipodal half-period.
It fails the required same-orbit relation, and the new four-column region
catches the whole family. These results narrow the remaining problem to
compatible arithmetic and actual critical-orbit geometry. They do not yet
prove uniform odd-root extinction, unrestricted auxiliary termination, or
ordinary Lychrel existence.

## 1. Objects and the meaning of the theorem

For canonical base-b representations, ordinary reverse-and-add is
T_b(n)=n+reverse_b(n). A Lychrel seed never reaches a palindrome; an initially
palindromic seed succeeds at step zero. The auxiliary system studied here
retains a word of width n, including leading zeros. With R_n denoting
width-n reversal, it uses

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

The extra addition and the domain condition matter. A necessary prefix
relation for Q_b can have paths without a realizable finite center, so a
statement about that relation must not be silently transferred to T_b.

A radial digit sums the two digits equally distant from the outside. A
raw row (a,d,e,f,p) has Boolean carries and 0<=p<b. Reading radial x,
emitting radial y, and entering (A,D,E,F,p') obeys

    u=x+a-b*A,              v=x+D-b*d,
    low=u+v+e-b*E,          p'=u+v+F-b*f,
    y=p+low.

All intermediate digits are in [0,b-1] and 0<=x<=2b-2. Starting from
(0,0,1,0,0) or (0,0,1,1,1), a length-L path defines the necessary
inverse-prefix relation with unrestricted terminal carries. A stationary
reference has a root-return path with x=y in every column.

Throughout the extinction theorems, the reference is stationary-positive,
has exactly two critical sites, and satisfies v2(b+5)=2. Put

    b=2m+1, N=4m+9=2b+7, g=-2,
    L=ord_N(g), P=L/2, J=P-2, H=<g>, K=<4> modulo N.

The stationary classification gives m=3 modulo four, N=5 modulo sixteen,
gcd(N,15)=1, L=4 modulo eight, and g^P=-1. Positivity excludes 5 from H;
critical membership requires 3/5 in H. The modular coordinate evolves as
w'=g*w, with root coordinate 5/2 and critical coordinates -3/4 and 3/4.
These arithmetic consequences are used together with stationary legality.

Orient the first critical site as -3/4 at relative phase zero. The
incoming first-site pulse at phase two is the complete superset

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

The inner-row reduction makes the outer row read one of two outputs,
C_t or C_t+m, through the usable interior half-arc. Extinction means that
this entire incoming superset becomes empty by J-1. A mandatory signed-root
visit has either even or odd relative phase; these labels describe the
visit parity, while b is odd in both cases.

The [reset composition](odd-two-critical-reset.md) converts this extinction
into the third normalized reset and exclusion of fourth avoiding chains
in the same necessary L-pair relation. It does not imply that a hypothetical
earlier local window was unreachable. The
[preceding continuation](odd-pulse-conductor-research-continuation.md)
supplies the inherited theorems used below:

| Qualifying class | Sufficient size or order condition | Conclusion |
| --- | --- | --- |
| Even relative root phase | N>=2^28 | Extinction by J-1 |
| Either root parity | N>=2^44 and L>=N/1024 | Extinction by J-1 |
| Either root parity | N>=2^44 and L>(200/3)sqrt(N)(1+ln N)+50/3 | Extinction by J-1 |

All include arbitrary boundary history before the terminal extinction
window. Their proofs, rather than a finite experiment, support the new
unbounded consequences.

## 2. Order growth and fixed prime support

For each odd prime p, define

    d_p=ord_p(-2),
    w_p=v_p((-2)^d_p-1)=v_p(2^(p-1)-1).

The valuations agree because d_p divides p-1 and the quotient is coprime
to p. For a=1 modulo p, odd-prime lifting gives
v_p(a^q-1)=v_p(a-1)+v_p(q). Expanding (1+p^w u)^q proves the unit-exponent
case; raising to p increases the valuation by exactly one. This yields

    ord_(p^e)(-2)=d_p*p^max(e-w_p,0).

For N=product p^e_p, let

    W(N)=product p^min(e_p,w_p).

Each p^max(e_p-w_p,0) divides the local order, hence L. These prime-power
factors are pairwise coprime, so

    N/W(N) divides L, and L>=N/W(N).                (1)

No product of the possibly overlapping d_p is used. Cross-divisibility
between different local orders only strengthens this lower bound.

For N>=2^44, monotonicity and ln2<7/10 give

    (1+ln N)/N^(1/4) <= (1+44 ln2)/2^11
                       <159/10240<1/64.

The inherited length threshold is therefore less than
(25/24)N^(3/4)+50/3. If N>=16W(N)^4, then (1) gives L>=2N^(3/4).
The remaining margin is at least (23/24)N^(3/4)-50/3, which equals
8232020634 at N=2^44 and increases thereafter. Thus

    N>=2^44 and N>=16W(N)^4                        (2)

prove extinction, with equality permitted in both hypotheses.

For a fixed finite set S of odd primes, put C_S=product_(p in S) p^w_p.
Every modulus supported on S satisfies W(N)<=C_S. Consequently every
qualifying such modulus is extinct once

    N>=max(2^44,16C_S^4).                          (3)

Only finitely many potentially exceptional qualifying moduli remain on
each fixed support. This includes independently varying exponents and
omitted primes. It does not assert that the finitely many smaller cases
have been checked, or that every power of a qualifying seed stays
qualifying. An unbounded sequence of actual qualifying survivors would
necessarily have unbounded largest prime factors.

Two useful uniform classes allow the support to vary. If e_p>=5w_p for
every factor, then N>=W^5. For W>=16 this implies N>=16W^4; for W<=16
the same implication follows from N>=2^44 because 16W^4<=2^20. Thus
weighted exponent five suffices at 2^44. If e_p>=3w_p, then L>=N^(2/3).
At N>=2^72,

    (1+ln N)/N^(1/6)<257/20480,
    (200/3)sqrt(N)(1+ln N)<(1285/1536)N^(2/3).

The margin (251/1536)N^(2/3)-50/3 is positive throughout that range.
Weighted exponent three therefore suffices at 2^72. In particular,
sufficiently large qualifying cubeful moduli with non-Wieferich prime
factors are covered without fixing the support.

Replacing W universally by rad(N) is invalid. At p=1093, d_p=364 and
w_p=2, so ord_(1093^2)(-2)=364<1093=N/rad(N). This is an arithmetic
counterexample to a proposed bound, not a pulse-survival example. The
[full derivation](odd-pulse-fixed-support-extinction.md) also gives the
eventual criterion W(N)<=N^alpha for every fixed alpha<1/2; no cutoff
uniform as alpha approaches 1/2 is inferred.

## 3. Global parity and synchronized local phases

Choose e with g^e=3/5. The critical coordinate equals g^(e-1) times
the root coordinate, so the relative signed-root parity is 1-e modulo
two. Since N=5 modulo eight, the Jacobi symbol of g is -1. Hence

    Jacobi(15,N)=(-1)^e.

Under qualification, the odd-root classes modulo 240 are
53,181,197,229; the even-root classes are 37,101,133,149. This
factorization-free test distinguishes parity after membership is known.

There is stronger local information. At p dividing N, write p-1=2^a q
with q odd. The inherited order restriction is ord_p(g)=4u with u odd
and u dividing q. Thus G_p=g^q has order four, and

    R_p=(3/5)^q=G_p^e modulo p.                   (4)

Every prime must select the same e modulo four. In the odd-root case
e=2j, so R_p must be one common sign (-1)^j. The necessary local
condition is that 3/5 be a 2^(a-1)-st power modulo p; its quadratic
consequence restricts p modulo 60 to 1,17,49,53. Neither condition
settles the remaining odd-order logarithm compatibility.

For p=137, G_p=R_p=37 and 37^2=-1. It forces e=1 modulo four, so
137 cannot divide any odd-root modulus, despite passing Jacobi(15,p)=+1.
For 6661 and 8389, the respective logarithms are 1560 and 790 modulo
their local orders. Their phases are zero and two modulo four. Thus no
modulus divisible by both primes can satisfy global critical membership,
regardless of exponents or extra factors. Individually legal local
factors cannot be combined without this compatibility check.

The [local-phase proof](odd-pulse-local-phase-arithmetic.md) certifies
8389 prime and

    ord_8389(-2)=2796=4*3*233,
    (-2)^2796=1+7849*8389 modulo 8389^2,
    (-2)^790=3/5 modulo 8389,
    5^2796=691 modulo 8389.

The nonzero lift supplies the full principal-unit kernel, giving order
2796*8389^(k-1) and lifting the critical logarithm with phase two
modulo four. The last residue excludes 5 from the subgroup at every
lift. The qualifying powers are exactly positive k=1 modulo four.
For k>=5, L/N=2796/8389>1/1024 and N>2^65, so the inherited theorem
applies. For k=1, the independently validated complete archive becomes
empty at relative phase 14, before J-1=1395. This closes the entire
8389 family, including its finite first member.

Both common local signs occur in infinite qualifying odd-root families:
6661 gives +1 and 8389 gives -1. With h=L/4 odd and common sign sigma,
the remaining necessary arithmetic condition can be written

    N divides gcd(4^h+1,3^h-sigma*5^h).            (5)

The plus and minus gcds are coprime and neither contains three or five.
One cannot mix their prime factors independently. Equation (5) does not
by itself give a sufficient lower bound on L. Adding the torsion sign
to the rational generators 4 and 3/5 also does not create a third
multiplicatively independent generator for the earlier packing argument.

## 4. Exact transfer of finite fatal words

For an outer row set rho=p+e-f and, on an edge, z=E-f. Relative to the
stationary row (c,d,r), the exact annotations are

    2rho=2r+s+hm, h odd,
    s'=-s+2epsilon+4z,
    h'=2K_0+2beta-h+4z, beta in {0,1}.

Here K_0=1-3d at even phases and d-1 at odd phases;
epsilon=1-2d or c+D-1 respectively, so |epsilon|<=1. Only exceptional
normalized values -1 and 2m+1 permit a nonzero switch; ordinary values
0 and 2m remain legal. The all-history cocycle bounds memory by

    |s_t|<=F(t)=2t-3+4 floor((t-2)/3).

Every usable even start t<=P-8 therefore admits the budget
S_L=F(P-8)<5L/3, for P>=10. This can be much smaller than the fixed
budget m/16 when L/N is small.

Put u_j=r_(t+j)/m. The four open half-unit cells have legal odd-height
sets {1,3}, {-1,1}, {-1,1}, {-3,-1}. If, for j=0,...,k,

    dist(u_j,(1/2)Z)>(S+2j+2)/(2m),                (6)

then every path with incoming |s|<=S has no switch, memory at most
S+2j, and heights contained in the finite occupancy recurrence

    H_(j+1)={2K_0+2beta-h: h in H_j, beta in {0,1}}
              intersect the next legal height set.

Indeed the provisional zero-switch difference is
q/m=u_(j+1)+(s_star+h_star*m)/(2m). Condition (6) excludes each of
-1,0,2m,2m+1, and any difference outside the legal range has no edge.
The endpoint exchange law therefore forces z=0, proving the induction.
An empty occupancy set is a sufficient exact extinction certificate;
the converse realization of every occupancy path is unnecessary.

For the limiting map T(v)=2(1+floor(v))-2v, start v_0=u_0. The exact
reference error satisfies E_(j+1)<=2E_j+2/m, so E_j<=2(2^j-1)/m.
Thus the limiting clearance condition

    dist(v_j,(1/2)Z)>
        [S+2j+2+4(2^j-1)]/(2m)                   (7)

implies (6) and matching cells by induction. This gives a general
route from rational affine cylinders to exact raw certificates. The
geometric error term cannot be held fixed when word length grows.

## 5. A fourth column enlarges the exact fatal interval

The [short-memory proof](odd-pulse-short-memory-fatal-words.md) uses
the exact seed congruence to sharpen (7) for one useful word. At an even
start of class A or C, assume |s|<=S, m>=9S+24, and a usable four-column
reference segment. Then all incoming histories die if

    (7m+S-6)/16 <= r <= (23m-S-12)/32.             (8)

The seed class is s=3 modulo four. The left part, ending at
(11m-S-8)/16, is the inherited three-column interval. In the extension
strip the reference values are

    r1=2m-2r-c,
    r2=4r+2c-2m,
    r3=6m-8r-4c.

Only initial heights -1 and 1 are legal. Direct output subtraction
reduces every potential surviving path to

    alpha=(5m+2-4r-2c-s)/2,     m+2<=alpha<=2m-1,
    beta =(8r-5m+4c+s-4)/2,    1<=beta<=m-2,
    gamma=(15m+6-16r-8c-s)/2,  gamma>=m+2.

The alternatives differ by m and are illegal. Gamma is even because
m=s=3 modulo four; it cannot equal the exceptional value 2m+1.
Gamma=2m remains allowed. From every remaining gamma, the larger fourth
difference is

    (32r+16c+s-23m-8)/2<=-2,

so neither output has a legal edge. Complementation covers D/B with r
replaced by 2m-r. This proof retains the entire earlier boundary history.

The residue condition is substantive. At m=443,S=27,c=0,r=306,s=-19,
the wrong class s=1 modulo four allows the raw witness
518 -> 506 -> 105 -> -1 -> 233, with outputs 1024,611,992,232.
Its exceptional exchange explains precisely why discarding the seed
congruence would invalidate (8).

Let l and u be the ceiling and floor of the endpoints in (8). The
coordinate intervals [l+2,u+2], [l+2m+6,u+2m+6] and their antipodes
form F4=-F4, with

    |F4| >= (9N-12S-209)/32.                     (9)

Using S=S_L, the limiting density is at least 9/32 as L/N tends to zero.
The easy sufficient size condition N>=60L+105 ensures m>=9S_L+24.
A visit at an even start t<=P-8 then proves extinction before J-1.
The former modulus-17 limiting obstruction is caught because
7/64<3/17<23/128. This removes that example without asserting that
every qualifying orbit must visit F4.

## 6. Paired avoidance and the missing same-orbit constraint

The older fixed-budget region F, at S=m/16, is contained after scaling
in the closed union [113,175], [337,399], [625,687], [849,911], each
divided by 1024. Requiring both 3z and 5z to avoid these holes under
z -> 4z modulo one gives a finite paired relaxation. Its exact open-atom
graph has 167 partition endpoints, 102 retained atoms, and 244 edges.
Its cyclic components have sizes 70,2,2. The main component admits odd
paths to complementary atoms; antipodality alone does not empty it.
Partition endpoints remain outside this graph classification.

The [paired-avoidance proof](odd-pulse-short-orbit-paired-avoidance.md)
constructs the unbounded family

    h=25u, u positive and odd, 5 does not divide u,
    N=(4^h+1)/125.

Lifting gives v5(4^h+1)=3. The modulus is 5 modulo sixteen, coprime
to fifteen, and has all prime factors 1 modulo four. The order of four
is exactly 2h: a proper order 2d would have d<=h/3, but
N>4^(h-4)+1>4^d+1, contradicting divisibility. Hence L=4h.

Positivity also holds uniformly. If 2^j=qN+/-5 with j<2h, then
0<=q<=62 and 2^j divides the nonzero q+/-625. This excludes j>=10;
the smaller powers are too small to satisfy the original equation.
Analogous bounded-quotient arguments prove 3/5 outside K and 77 outside K.

Both unit cosets 231K and 385K avoid the old region F. With
z=77/N=9625/(4^h+1), the first-half coordinates differ from the
dyadic numbers a*9625/4^r, a in {3,5}, by less than 2^-36. The
eighteen values r=1,...,9 have clearance at least 53/262144 from the
closed holes; r>=10 lies below the first hole. Antipodality supplies
the other half. The full dyadic table and the bounded-quotient steps
are retained in the thematic proof.

This family satisfies several arithmetic requirements but its two cosets
are different. In fact the critical-coordinate coset 3K meets the old F at

    j=h-5, y=3*4^(h-5)=(375N-3)/1024,
    relative phase P-8.

The new region F4 catches the entire paired family as well. In 231K,
take j=h-9 and y=231*4^(h-9), so

    262144*y=28875N-231.

For S=S_L<20h/3, membership in the new C interval is equivalent to

    203N>=16384S+168167,
    18229N>=8192S-2279.

Both follow from N>2^h>=1024(h+1), as does m>=9S+24. The visit
occurs at P-16, within the usable range. This is a region encounter;
raw extinction requires the local theorem's reference and seed premises.
The example consequently obstructs only the old paired relaxation,
and supplies no counterexample to the new four-column route.

## 7. The remaining mathematical gap

There are now three complementary restrictions on a potential unresolved
odd-root instance. Its prime factors must obey one synchronized local
phase, its order must remain outside the sufficient length ranges, and
its actual critical orbit must avoid every applicable finite-word
certificate. An unbounded surviving family cannot have fixed prime
support or remain in the weighted cubic class beyond its cutoff.

None of these facts yet proves that every actual coset 3K=5K meets
F4, or that avoiding F4 preserves a nonempty seed-reachable frontier.
The old symbolic relaxation forgets the same-orbit identity; a local raw
survivor forgets reachability from the complete seed; a character count
does not resolve an arbitrarily short orbit. These are different missing
implications and must remain separate.

The most direct next structural question is whether the remaining
four-column avoidance language can coexist with the single global
logarithm and the actual critical numerator. A complementary route is to
use longer fatal words with explicit clearance, carrying the true
memory budget and the geometric reference error. Either route must
retain endpoint contacts or exclude them by a proved margin.

## 8. Evidence and reproducibility

The four thematic packages retain all intermediate derivations and the
failed shortcuts. Their companion controls use integer and rational
arithmetic. They are bounded checks of the proofs, not substitutes for
unbounded arguments.

| Package | Saved finite controls |
| --- | --- |
| Fixed support | Ten prime certificates, two delayed lifts, 42 prime-power and eight mixed-support orders, one failed radical bound |
| Local phase | Complete eight-class parity table, fixed prime signatures, incompatible CRT phases, archived complete 8389 base case |
| Finite fatal words | 3,168 extension cases, 101,376 complete raw sources, 284,268 edges, 700 ordinary boundary rows; 256 clearance cases and 64 exact depth-four cylinders |
| Paired avoidance | Exact finite graph, eighteen dyadic entries, 1,100 selected coset residues for h=25,75,175, old and new region encounters |

Each package has a separate independent proof review. The
[integration audit](odd-pulse-short-orbit-integration-audit.md) distinguishes
those reviews, the producer controls, and the inherited certificates.
The integrating author checked this narrative against the thematic
sources, and a separate reviewer checked the synthesis for scope and
numerical consistency. No proof-assistant certificate is asserted.

The frozen conductor checkpoint retains 2,140 non-overview direct
bindings across 2,125 distinct paths. Its 1,254 tests and subsequent
deltas 28,21,14,7 are preserved without rerunning the historical suites
or scans. Verification of this continuation is available with

```sh
python3 -B scripts/check_short_orbit_pulse_checkpoint.py
```

The research objective remains active. The results concern the specified
auxiliary prefix relation; an ordinary Lychrel seed has not been proved
by this continuation.
