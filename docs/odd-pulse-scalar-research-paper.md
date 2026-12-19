# Scalar memory and conditional extinction in an odd-base carry tail

## Abstract

We study the remaining isolated pulse in the two-critical, valuation-two
stationary carry problem for retained-width auxiliary reverse-and-add.
We prove that, up to its first normalized boundary hit, the full raw
carry tail has an exact scalar existence projection and at most sixteen
normalized states. We give a closed initial segment of logarithmic length,
which rules out an extinction bound independent of the base. Beyond that
segment, an explicit three-column interval forces extinction, including
all carry choices. A complete producer scan of 12,499,994 base parameters,
independent replay of its 141 selected controls, and independent replay
of 26 large prime-power tails support the remaining conjecture. The
missing step is uniform control of the reference itinerary and its
accumulated scalar discrepancy. We do not prove that step, the third-row
reset, or a new ordinary Lychrel number.

This paper is a self-contained account of the new tail analysis, with the
prior reduction stated explicitly as an imported theorem. The repository's
[foundational paper](carry-structures-research-paper.md) and
[first supplement](carry-structures-research-supplement.md) contain the
larger finite-center and temporal framework. Detailed proofs and evidence
for the present results are linked below. No novelty claim is made.

## 1. The auxiliary system and the precise open statement

For base b, let R_n reverse exactly n digits, retaining zeros. The
auxiliary map is

    v=c+R_n(c),
    Q(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.          (1)

This retained-width two-addition map is a tool for studying carry
structures. Its stationary radial words and inverse-prefix paths must
not be identified with an infinite ordinary reverse-and-add orbit of a
finite integer without an additional realization and continuation proof.

Put b=2m+1>=51. A stationary-positive base has a legal stationary word S
starting at the Q root. Its ordinary carry coordinate has modulus
N=2b+7=4m+9 and evolves by multiplication by -2. A critical site has equal
first carries and raw pending digit m. In the case considered here there
are exactly two critical sites i1<i2 and v2(b+5)=2, so m=3 modulo four.
Put J=i2-2. Their separation is L/2, where L is the stationary root-word
length, and L/2 is 2 modulo four.

The imported [pulse-memory theorem](odd-pulse-memory.md) proves that any
failure of the third normalized inverse-row reset at J must arise from
a length-one pulse at i1. Other histories either reset or die locally.
Complementing digits and carries when necessary makes i1 a critical A
site. At relative phase t=2 after i1, an exact incoming-superset reduction
has raw two-row seed

    inner=(0,0,1,f,2m-2+f),
    outer=(1,0,e,F,(m-1)/2-e+F),                     (2)

with f,e,F independent bits. Root-reachable states are contained in this
seed; equality for every parameter is not assumed.

Throughout the reference-interior interval through J the inner row can
be removed exactly. If its current first carries are (a,d*) and the next
reference normalized digit is r', its update and output choices are

    A=d*,  D=(r'-a) mod 2,
    C=(r'-a-D)/2+b*d*,  output in {C,C+m}.            (3)

The outer normalized seed is `(1,0,e,(m-1)/2)`. Emptying this whole tail
by J would be sufficient for the proposed third reset. It is stronger
than necessary: a surviving tail with the correct final normalized value
might also permit the reset. Neither alternative is established uniformly.

## 2. Raw equations and an exact scalar projection

A raw inverse row is (a,d,e,f,p), with normalized value rho=p+e-f.
Write the next carry bits as A,D,E,F and the row's emitted symbol as x.
For required output y the column equations are

    u=x+a-b*A,  v=x+D-b*d,
    low=u+v+e-b*E,  p'=u+v+F-b*f,  y=p+low.          (4)

Every digit belongs to [0,2m], and x belongs to [0,4m]. Normalization gives

    rho+rho'=y+(b+1)*(E-f).                          (5)

The complete normalized inverse law is rho'=tau_b(y-rho), where tau_b
exchanges -1 and b and fixes 0 through 2m; arguments outside [-1,b]
have no edge.

**Theorem 1 (first-hit scalar projection).** Starting from (2), and
stopping at the first outer value in {-1,0,2m,b}, the scalar frontier is
exactly

    R_2={(m-1)/2},
    R_(j+1)={tau_b(C_j+f*m-rho): rho in R_j, f in {0,1},
             -1<=C_j+f*m-rho<=b}.                   (6)

Before that event all values have a common residue modulo m, there are
at most two values, and there are at most sixteen full normalized rows.

For the proof, suppose rho and t=y-rho are strictly interior. Digit bounds
force E=f and A=d. A switch A!=d would make |u-v|>=2m and hence the
extreme digit pair {0,2m}, giving a boundary target. Parity now forces
D=(t-a) mod 2, and the complete interior column is

    x=(t-a-D)/2+b*d+m*f,
    u=(t+a-D)/2+m*f, v=(t-a+D)/2+m*f,
    low=t+e-f, p'=t-f+F.                            (7)

All expressions are legal for both f and F and every source e. Thus
interior projection preserves both second-carry values and all raw fibers;
there is no lost compatibility condition in successive scalar choices.

At a first boundary, set A=d,D=a and x=m-a+b*d, obtaining u=v=m.
For targets 0,2m,b,-1 respectively, the tuples (e,f,E,F) can be
(1,1,1,1), (0,0,0,0), (1,0,1,0), (0,1,0,1).
They realize differences 0,2m,-1,b. The required e is available before
the first boundary. Hence scalar boundary hits are real raw hits too.

Finally, before a boundary, s_(j+1)=C_j-s_j modulo m. The interval
[1,2m-1] has at most two representatives of one residue. Multiplying by
four first-carry pairs and two e bits proves the sixteen-row bound.
The full derivation and implementation contract appear in the
[scalar projection note](odd-pulse-scalar-projection.md).

For computations, write rho=s+h*m, h in {0,1}, and C-s=s'+k*m with
0<=s'<m. The candidate target level is k+f-h. This leaves a residue and
three possible nonempty occupancy sets. At residue zero only level one
is interior. Boundary exchange is still checked before continuing.

## 3. The initial transient cannot have bounded length

Define z_t=3*2^(t-2) and H_t=2z_t-2t-1 for t>=2.

**Theorem 2 (exact initial frontier).** If m>=27, m=3 modulo four,
T>=3, and m>=H_T+6, the full normalized frontiers through T are:

| Phase | Rows, with e independently 0 or 1 |
| --- | --- |
| 2 | (1,0,e,(m-1)/2) |
| Odd t>=3 | (0,1,e,(m+H_t)/2) |
| Even t>=4 | (1,0,e,(m-H_t)/2), (1,1,e,(3m-H_t)/2) |

Every listed row has its full raw fiber. The reference is B with
r=2m+2-z_t at even t, and C with r=z_t-2 at odd t. Its target values
from phase three onward are even, keeping the inner first carries at
(0,0). The smaller outputs in (3) are z_t-1 for even t and m+1-z_t
for odd t.

Subtraction of these outputs from the displayed frontiers proves the
induction. At an even-to-odd step the unique retained scalar value is
(m+H_(t+1))/2; all rejected alternatives are at most -3 under the margin
six. At an odd-to-even step both displayed targets are interior. Equation
(7) then gives their exact first carries and complete fibers. The margin
is essential to this proof: with m=39,t=5 the discarded difference would
be -1 and produces a legal target b=79.

The [prime-power theorem](odd-prime-power-families.md) supplies qualifying
bases b_k=(1781^k-7)/2 for every k=1 modulo four, with
m_k=(1781^k-9)/4 and critical separation 102*1781^(k-1). For any fixed
T, infinitely many such k satisfy the theorem's condition and place T
strictly before J. Hence the incoming-superset tail has no extinction
phase bounded by a constant independent of the base. This says nothing
against extinction before J, which also grows with the base.

The exact transient has logarithmic length in m. It can be skipped
symbolically when studying the subsequent itinerary. The
[transient note](odd-pulse-logarithmic-transient.md) includes every
induction step and the boundary counterexamples.

## 4. A concrete sufficient extinction interval

A positive post-transient result retains the integer discrepancy instead
of assuming it vanishes. At an even phase suppose the reference is A
with normalized value r and the scalar frontier is contained in

    {r+(s-m)/2, r+(s+m)/2},  s odd.                  (8)

Define

    r_0=r, r_1=2m-2r, r_2=4r-2m, r_3=6m-8r,
    alpha=(5m+2-4r-s)/2,
    beta=(8r-5m-4+s)/2,
    gamma=(15m+6-16r-s)/2.                          (9)

**Theorem 3 (three-column extinction).** Suppose every r_i is in [1,m-1],
both values in (8) are in [1,2m-1], and

    m+2<=alpha<=2m-1,  1<=beta<=m-2,
    gamma>=2m+2.                                    (10)

Then the tail is empty three columns later, regardless of its raw carries.

Indeed the three smaller outputs are 3m+1-r, m-r_1-1, 3m+1-r_2.
The first column gives only alpha,alpha+m,alpha+2m as candidates, of
which only alpha lies in [-1,b]. The next gives beta-m,beta, of which
only beta survives. The final candidates gamma,gamma+m both exceed b.
All discarded negative candidates are at most -2; no exceptional -1
branch has been silently removed. This proof uses an overapproximation,
so it remains valid for any subset of the starting raw rows.

A simple sufficient interval is

    m>=35, |s|<=m/16, 21m/32<=r<=43m/64.             (11)

Complementation gives the D version via r->2m-r and s->-s. The sharper
conditions (9)-(10) explain the final three columns of the certified
base-887 and base-4911 tails. What is not proved is that every qualifying
reference must encounter such an interval while its discrepancy is
controlled. Expansion of the reference coordinate by -2 alone does not
supply that arithmetic encounter theorem.

## 5. Experiments, independent checks, and limitations

| Evidence | Scope | Result |
| --- | --- | --- |
| Large prime-power replay | 26 parameters k=1,5,...,101; 14385 columns | Full raw two-row replay agrees; all empty before J; largest base 1090 bits |
| Broad producer scan | 12499994 bases b=55,63,...,99999999 | 359356505 columns; no cap reached; 123 special controls |
| Independent range controls | All special controls, delay records, base 887; 141 bases | Complete projected frontiers agree with independent raw replay |
| Special-control root classification | 123 bases | 92 positive with q=0, 3 positive with q=1, 28 nonpositive; none positive with q=2 |
| Safe-prefix controls | 994 small parameters and 7 large parameters | 9644 raw columns agree with closed frontiers |
| Three-column criterion controls | 1368 cases, including two certified tails | Raw carry frontiers empty as predicted |

The broad scan includes bases whose critical seed is not in their actual
root orbit. It saves boundary contacts, reference stops, and every
nonempty frontier two phases before a following critical site. Only
those possible obstructions require root classification for its bounded
question. The full range has one producer; independent replay covers
141 selected controls, not all 12,499,994 parameters. The longest observed
terminal phase, 124, is a finite statistic, not a uniform bound.

Several failed generalizations delimit the proof. Base 55 has a local
exceptional endpoint but no critical site in its stationary root. Base
223 survives to a later reference endpoint with the same q=0 limitation.
Even positive critical-root membership is insufficient: base 30,973,311
has q=1 and reaches the exceptional outer value -1 at phase 27.
Therefore a proof that ignores the exact two-critical hypothesis would
need to account for genuine counterexamples.

The infinite local family b=3*2^(2n-1)-8n+7, n>=3, reaches rho=b at phase
2n-1 by an explicit threshold -1 difference. Its qualifying root membership
is not asserted. Complete subgroup tests for n=2 through 20 find no
qualifying member; this is a finite failed attempt at an arithmetic
exclusion, not a theorem for every exponent.

The [independent review](odd-pulse-scalar-transient-review.md) checks all
three new theorems and preserves these endpoint attempts. The
[range-scout note](odd-pulse-tail-range-scout.md) records exact stopping
rules, overlap counts, arithmetic bounds, and reproduction commands.
The new large-family replay leaves the old producer-only record untouched.

## 6. The remaining proof obligation

The reduction now separates two explicit issues. Before a boundary,
existence depends only on a deterministic residue and two occupied
levels; hidden first carries cannot repair or remove a scalar hit. A
uniform argument must nevertheless control boundary events or analyze
their exact continuations. After the logarithmic prefix, Theorem 3 gives
an explicit sufficient region for extinction, but neither an inevitable
visit nor sufficiently small discrepancy is proved.

The root-coordinate arithmetic distinguishes the desired class from the
observed local counterexamples. With H generated by -2 modulo N, the
two-critical, positive case requires the critical coordinate to be in
the root orbit, the opposite critical coordinate to be in the same orbit,
and the forbidden trap ratio to be absent. For unit critical coordinates,
these tests can be expressed using membership of -10/3 and -1 in H and
absence of 5. Relating those arithmetic constraints to (6) and (9) is a
specific next target. A finite absence of counterexamples does not supply
that implication.

The research goal remains active. No general odd-base pulse extinction,
third normalized reset, or ordinary Lychrel existence result is claimed
by this paper.
