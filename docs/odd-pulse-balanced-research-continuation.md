# Balanced orbit counts and uniform odd base pulse extinction

## Abstract

We prove complete first-site pulse extinction for every stationary-positive,
two-critical, valuation-two odd-base reference with N=2b+7>=2^44, in the
necessary L-pair inverse-prefix relation of retained-width auxiliary
reverse-and-add. Both relative root parities are covered, with arbitrary
earlier boundary history. The new ingredient handles odd relative roots
when N>1280 and N>=60L+328, where L=ord_N(-2). Together with the inherited
long-orbit theorem, it removes the order-length restriction at the stated
cutoff.

The arithmetic argument uses K=<4> modulo N and the actual root condition
3K=5K. These equal cosets have equal visit counts in every interval. An
explicit integer potential on a finite interval graph shows that a periodic
orbit beginning at 1/N cannot avoid a punctured fatal region while satisfying
those count equalities. The certificate has 386 vertices and 852 edges;
two independent implementations reconstruct its graph and verify its
inequalities. Exact terminal arithmetic converts the encounter into a
usable three- or four-column extinction window.

Complementary results give an exact recurrence and exponential decay for
the complete limiting occupancy language, a finite-base counting bound,
and unbounded nonqualifying families that survive every finite fatal-word
test. They explain why the arithmetic condition is necessary to this
approach. Smaller qualifying moduli, all-width entry, unrestricted auxiliary
termination, and further ordinary Lychrel constructions remain separate
problems. The repository's previously proved ordinary constructions in
other bases are unaffected; this continuation supplies no new one.

## 1. Systems and qualifying references

For a canonical base-b representation, ordinary reverse-and-add is
T_b(n)=n+reverse_b(n). An ordinary Lychrel number never reaches a palindrome;
an initially palindromic seed succeeds at step zero. The auxiliary system
used here retains a width n, including leading zeros. If R_n reverses
exactly n digits, it is

    v=c+R_n(c),
    Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

The extra addition and domain restriction distinguish Q_b from T_b.
The necessary prefix relation for Q_b also omits finite-center realization,
so an exclusion in that relation is not an ordinary Lychrel construction.

A radial digit is the sum of two digits at equal distance from the outside.
A raw row (a,d,e,f,p) consists of four Boolean carries and 0<=p<b. Reading
radial x, emitting radial y, and entering (A,D,E,F,p') obeys

    u=x+a-b*A,             v=x+D-b*d,
    low=u+v+e-b*E,         p'=u+v+F-b*f,
    y=p+low.

All intermediate digits are in [0,b-1], and 0<=x<=2b-2. A length-L path
starts at (0,0,1,0,0) or (0,0,1,1,1), with unrestricted terminal carries.
A stationary reference has a root-return path with x=y in every column.
The extinction theorem concerns references that are stationary-positive,
have exactly two critical sites, and satisfy v2(b+5)=2. These are the
qualifying references throughout this paper; the displayed arithmetic
consequences alone do not replace stationary legality.

Write

    b=2m+1>=51, N=4m+9=2b+7, g=-2,
    L=ord_N(g), P=L/2, J=P-2, G=<g>, K=<4> modulo N.

The [stationary arithmetic](odd-pulse-root-arithmetic-cocycle.md) gives
N=5 modulo sixteen, gcd(N,30)=1, L=4 modulo eight, and g^P=-1.
Positivity excludes 5 from G. Critical membership requires 3/5 in G.
The coordinate evolves by w'=g*w; the root coordinate is 5/2 and the
critical coordinates are -3/4 and 3/4, with division modulo N.
Relative root parity means the parity of a mandatory signed-root visit
after orienting the first critical site at -3/4. In the odd-root case,
3/5 belongs to K, so 3K=5K. Also -1 belongs to K.

At relative phase two the complete incoming first-site pulse superset is

    (1,0,e,f,(m-1)/2-e+f), e,f in {0,1}.

Extinction means that every path from this superset dies by J-1. Earlier
ordinary or exceptional boundary contacts are allowed. The
[reset composition](odd-two-critical-reset.md) then gives the third
normalized reset and exclusion of fourth avoiding chains in the same
necessary L-pair relation. Phase here is an inward spatial coordinate,
not a count of reverse-and-add iterations.

## 2. Main theorem and its two order ranges

**Theorem 1.** Every qualifying reference with N>=2^44 has complete
first-site pulse extinction by J-1, for either relative root parity.

The [inherited conductor theorem](odd-pulse-antipodal-cutoff.md) proves
extinction for even roots at N>=2^28, and for either parity when
N>=2^44 and L>=N/1024. The new statement is:

**Theorem 2.** A qualifying odd-root reference is extinct by J-1 whenever

    N>1280 and N>=60L+328.                         (1)

For N>=2^44 and L<N/1024,

    N-60L-328 > (964/1024)N-328 > 0.

At N=2^44 the last expression is exactly 16561393893048. Thus every
odd-root order lies in one of the two proved ranges, without a gap.
This proves Theorem 1 once Theorem 2 is established. The cutoff is
sufficient; no optimality is claimed.

## 3. Equal cosets impose equal interval counts

Let K=<4> modulo an integer N coprime to 30. The normalized orbit is
z_j=(4^j modulo N)/N. If 3K=5K, the lists 3z_j modulo one and 5z_j
modulo one visit the same finite set, with the same multiplicities.
Consequently their counts in each of the 256 bins [i/256,(i+1)/256)
are equal.

Define the closed core

    E=[57,91]/512 union [165,199]/512
      union [313,347]/512 union [421,455]/512.

Delete its four open bands of radius 1/4096 centered at
9/64,23/64,41/64,55/64. Denote the resulting eight closed intervals by
H. Both E and H are invariant under z -> 1-z. The inward margin in E
allows finite-base memory; the punctures in H exclude encounters too
late to use a fatal window.

**Theorem 3.** If N>1280, gcd(N,30)=1, and 3K=5K, then the scaled
coset 3K/N meets H.

This conclusion concerns the particular coset 3K and the orbit K
beginning at 1/N. It is not a cover of all translated cosets. For
example, the T(z)=4z modulo one cycle (6,7,11,10)/17 has equal
3- and 5-multiple sets avoiding H, but it omits 1/17.

## 4. An exact finite certificate for the encounter

Suppose both multiple orbits avoid H. Pull every component [a,b] of H
back by q=3 and q=5, obtaining [(a+k)/q,(b+k)/q] for 0<=k<q. Partition
the circle at those endpoints, at the quarter boundaries, and at every
i/(256q). Close this finite set under multiplication by four modulo
one. Every point lies on the lattice of denominator 61440=15*4096.

Retain the open atoms outside the pulled-back closed holes. There are
1953 endpoints, 1024 retained atoms, and 2160 directed edges. An edge
i -> j means T(atom i) contains atom j. Forward closure of endpoints
and the quarter boundaries make this relation exact. On each atom the
two bin indices

    a_i=floor(256*(3z modulo one)),
    b_i=floor(256*(5z modulo one))

are constant. Atom zero is (0,1/1280). Its strongly connected component
has 386 vertices and 852 edges.

The [published certificate](../results/odd_pulse_balanced_orbit_cover_certificate.json)
assigns an integer V_i to each component vertex and a common integer
weight lambda_s to each bin. On every component edge,

    C(i,j)=V_i-V_j+lambda_(a_i)-lambda_(b_i)>=0.   (2)

The four nonself exits from zero, to atoms 1,2,3,5, have cost one.
The self-edge has cost zero. All potentials and weights have absolute
value at most 27. Equation (2) is checked by exact integer arithmetic;
the graph is reconstructed from the rational endpoints.

No orbit point lies on a partition endpoint: its reduced denominator
is N, coprime to 30, whereas every partition endpoint has reduced
denominator supported on 2,3,5. Since N>1280, z_0=1/N lies in atom zero.
The periodic orbit lies entirely in its strongly connected component.
It must leave atom zero, since repeated multiplication by four without
wrap cannot be periodic at a positive point.

Sum (2) over one complete orbit. The V terms telescope. Equal bin
counts from 3K=5K make the lambda terms sum to zero. The total cost
is therefore zero. Every cost is nonnegative, yet the necessary exit
has cost one. This contradiction proves Theorem 3.

The computer-assisted part is the finite certificate, not a solver's
answer. Its discovery used exact rational linear arithmetic; verification
uses standard Python only. One independent implementation uses an integer
lattice, and another reconstructs fractions and graph reachability. Both
check all 852 inequalities without importing the author's graph builder.

## 5. The encounter must fit before the terminal phase

For a qualifying odd-root reference, even relative phases satisfy

    t=2+2j, w_t=-3*4^j modulo N.

Antipodal symmetry of H and 4^(P/2)=-1 give an H encounter among
t=2,4,...,P. Set

    S=F(P-6), F(t)=2t-3+4 floor((t-2)/3), S<5L/3.

This bounds the incoming memory at every even start through P-6,
including every earlier boundary history. The hypotheses imply P>=10:
the smaller possibilities P=2,6 would give N<=40 by the inherited
signed packing bound.

The exact four-column C and A intervals are

    C: [(7N+4S+41)/64, (23N-4S+1)/128],
    A: [(39N+4S+9)/64, (87N-4S-63)/128],

with integer rounding; the other two intervals are their antipodes.
The A interval is shifted from C by (N-1)/2. Comparing their endpoints
with E shows E is contained in their normalized union whenever
N>=32S+328 and N>=16S+252. The local size condition is
N>=36S+105, equivalent to m>=9S+24. All follow from (1) and S<5L/3.
An encounter by P-8 thus kills the complete incoming superset in four
columns before J-1=P-3.

The remaining even phases require a separate calculation:

| Phase | Coordinate | Consequence |
| --- | --- | --- |
| P | (N+3)/4 | Outside E |
| P-2 | (9N+3)/16 | Outside E |
| P-4 | (aN+3)/64, a=25,9,57,41 | Outside E or within a deleted band |
| P-6 | (aN+3)/256, a=9 modulo sixteen | Every E hit is in the exact three-column region |

For P-4 the only core coefficients are 9 and 41. Their distances from
the deleted centers are 3/(64N)<1/4096. For P-6 the only core
coefficients are 41,89,169,217. The eight exact three-column endpoint
margins, multiplied by 256, have the form cN-16S-d with

    (c,d)=(13,161),(3,15),(5,137),(11,39),
          (13,33),(3,143),(5,9),(11,167).

They are nonnegative under 3N>=16S+143 and N>1280, again implied
by (1). Three columns starting at P-6 end exactly at P-3=J-1.
Every encounter supplied by Theorem 3 is therefore usable. This
proves Theorem 2 and completes the proof of Theorem 1. The
[detailed proof](odd-pulse-balanced-orbit-cover.md) and
[independent temporal review](odd-pulse-same-orbit-arithmetic-balanced-review.md)
retain the individual endpoint calculations.

## 6. Why paired avoidance and longer words alone were insufficient

The [four-column paired construction](odd-pulse-four-column-paired-endpoints.md)
uses h=25u with u positive and gcd(u,30)=1, and N=(4^h+1)/125. The distinct unit cosets
549K and 915K avoid the closed limiting four-column region and its
finite-memory version for S>=1. Its exact endpoint analysis includes
one value approaching 7/64 from below. The family has antipodality,
the required modulus congruence, and positivity, but 3/5 and 183
are outside K. In the bin [3/64,4/64), the two cosets have counts
two and zero. Equality of bin counts rejects this relaxation.

The [complete limiting occupancy analysis](odd-pulse-longer-fatal-language.md)
also shows why increasing word length alone cannot suffice. With
u in (0,2), let T(u)=2(1+floor(u))-2u and divide into four half-cells.
Their legal height sets are

    G_0={1,3}, G_1=G_2={-1,1}, G_3={-3,-1}.

For phase parity p, cell i, and d=floor(i/2), put kappa=1-3d at
even phases and kappa=d-1 at odd phases. The complete occupancy update is

    H'={2*kappa+2*beta-h: h in H, beta in {0,1}} intersect G_(i').

Reducing by reflection and grouping two columns gives the exact matrix

    M=[1 0 0 1]
      [1 1 0 2]
      [0 1 0 0]
      [0 1 1 1].

Starting from the all-ones vector, write U_q=B_q+C_q for its second
and fourth components after q applications. There are exactly 2U_q
surviving cylinders of depth 2q, and

    U_(q+4)=3U_(q+3)-U_(q+2)+2U_(q+1)-U_q,
    U_0,U_1,U_2,U_3=2,7,20,57.

The positive vector v=(19,48,17,35) satisfies 7Mv<=20v. The total
surviving length is consequently bounded by

    U_q/4^q <= (83/17)*(5/7)^q.

The indefinite survivor set has measure zero and Hausdorff dimension
at most log(20/7)/log4<1. For even k=2q, fixed initial low carry,
and incoming budget S, the exact clearance calculation bounds the
number of possible surviving integer reference starts by

    2U_q*(floor(m/2^(k+1))+1)
      +5(k+1)(S+k-2)+50*2^k-25.

All failed clearance guards are included. If S=o(m), even k tending
to infinity with k<=log2(m)/2 and k<=sqrt(m/(S+1)) makes this count
o(m). A sparse exceptional set can still contain a prescribed arithmetic
orbit; density zero is not a deterministic encounter theorem.

Indeed, choose k>=0 with k!=4 modulo five and set

    Horder=25+150k, N=(4^Horder+1)/125,
    n=(53N+391)/252, u_0=4n/N.

At odd initial parity, the full occupancy has an antipodal limiting
cycle of exact period 4Horder. The construction concatenates affine
branches 4u-2, repeated 64u-86, and 4096u-6366. It satisfies the
modulus, positivity, and order conditions, but uniformly fails
3/5 in K. No finite fatal-word test kills this cycle, and no actual
raw seed history is inferred from it. The membership failure is
consistent with Theorem 1, including for its members above 2^44.

## 7. Arithmetic derivations retained from the parallel route

For N=product p^e_p, let d_p=ord_p(-2),
w_p=v_p(2^(p-1)-1), W=product p^min(e_p,w_p), D=lcm(d_p),
and Mlift=N/W. Exact prime-power lifting gives

    L=lcm(D,Mlift)=D*Mlift/gcd(D,Mlift).

The common divisor records how much prime-power order growth is
already absorbed by the local prime orders. If e_p>=2w_p and
gcd(D,Mlift)<=C, packing modulo W gives eventual extinction with
the explicit sufficient cutoff N>=2^(21600C+4). Prime supports
contained in [Q,2Q] have no such absorption, so C=1. For a fixed
positive odd cofactor A and varying prime p not dividing A, the
qualifying class N=A*p^e with e>=2w_p also has eventual extinction.

The uniform Theorem 1 supersedes these extinction cutoffs. The
[arithmetic derivations](odd-pulse-same-orbit-arithmetic-bounds.md)
remain useful for interpreting order growth, delayed lifting, and
the terminal P-6 margin. Their weaker conclusions are not listed
as remaining obstacles to the uniform theorem.

## 8. Verification and remaining questions

The final graph certificate is checked by the author and by two
independent implementations. The second independent review also
checks the terminal phases, memory inequalities, and short/long
overlap. A deliberately changed potential is rejected. The archived
unpunctured certificate has 248 vertices and 558 edges; it proves
an encounter but leaves the terminal timing issue, which motivates
the final punctures. Both versions are retained as intermediate work.

The [integration audit](odd-pulse-balanced-integration-audit.md) records
the exact source bindings, complementary proof reviews, and verification
scope. The primary reproduction commands are

```sh
python3 -B scripts/validate_odd_pulse_balanced_orbit_cover.py
python3 -B scripts/review_odd_pulse_balanced_orbit_cover.py
python3 -B scripts/odd-pulse-same-orbit-arithmetic-balanced-review.py \
  --certificate results/odd_pulse_balanced_orbit_cover_certificate.json
python3 -B scripts/check_balanced_pulse_checkpoint.py
```

The finite unresolved range is N<2^44 within the qualifying class.
The local condition (1) already settles some of those moduli; the
whole range has not been classified. Lowering the analytic cutoff
or producing a complete arithmetic classification is the next task.
Further implications for auxiliary termination require all-width
entry and finite-center realization arguments. Ordinary Lychrel
constructions from this route require an additional connection to canonical ordinary
reverse-and-add. No conclusion here supplies that connection.
