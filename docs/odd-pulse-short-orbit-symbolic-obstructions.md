# Short odd-root orbits: surviving languages and a necessary packing bound

## Results and proof boundary

This note studies the short-orbit case left open by the
[long-orbit extinction theorem](odd-pulse-long-orbit-extinction.md).
It establishes three facts, with different scopes:

1. The zero-memory scaling model has two freely concatenable six-column
   survivor branches. They give exponentially many finite itineraries and
   infinitely many periodic limiting survivors. Their complete periodic
   orbits cannot be antipodal, so this particular family is excluded as a
   complete qualifying reference cycle.
2. A different explicit twelve-column limiting survivor is antipodal and
   has denominator coprime to 15. Thus those two restrictions alone do
   not eliminate all limiting survivors. This example fails other actual
   root hypotheses.
3. Actual odd-root membership gives an elementary signed-coset packing
   bound. If `2*4^A*5^B<N`, then `P>=2(A+1)(B+1)`. A weighted version
   retains more points. This is a necessary arithmetic restriction, not
   an extinction theorem.

None of these constructions gives a raw path from the critical pulse
seed. In particular, a whole symbolic cycle and a path surviving only
through the usable critical half-arc are different assertions. Uniform
odd-root extinction and ordinary Lychrel existence remain unproved.

The frozen baseline is `results/character_pulse_checkpoint_verification.json`,
SHA-256 `967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7`.
This package does not modify that baseline or its bound files. Its
companion performs new explicit symbolic and arithmetic controls only;
it does not rerun an archived suite or a base scan.

## 1. The exact limiting language

The [lifted-memory derivation](odd-pulse-lifted-memory.md) assigns

    2rho=2r+s+h*m,             h odd,
    h'=2K+2beta-h              when the second-carry switch is zero,

where `beta` is zero or one. The formal scaling model drops the constant
terms divided by m and assumes `s/m -> 0`. Writing `u=r/m` gives

    T(u)=2(1+floor(u))-2u,       0<u<2.                 (1)

Only open quarter cells are used below. Cell i is `(i/2,(i+1)/2)`,
for i=0,1,2,3. Requiring `0<u+h/2<2` yields the legal odd heights:

| Cell i | Legal height set G_i |
| ---: | --- |
| 0 | {1,3} |
| 1 | {-1,1} |
| 2 | {-1,1} |
| 3 | {-3,-1} |

For phase parity p, put `d=floor(u)=floor(i/2)` and

    K=1-3d,    p even;
    K=d-1,     p odd.                                (2)

The exact subset transition of this formal model is

    H'={2K+2beta-h : h in H, beta in {0,1}} intersect G_(i'). (3)

Even-numbered cells map to cells 2 or 3; odd-numbered cells map to
cells 0 or 1. Formula (3) defines a deterministic occupancy update
once the reference itinerary is fixed. It retains all formal output
choices at that step. Constants, narrow endpoint regions, accumulated
memory, and raw carry reachability are absent from this model. The
results below do not silently restore any of them.

## 2. Two full return branches

Take the common state with even phase, `u in I=(1,3/2)`, and
`H={-1,1}`. There are two six-column returns to this state:

| Step j | Branch A cell | A occupancy | Branch B cell | B occupancy |
| ---: | ---: | --- | ---: | --- |
| 0 | 2 | {-1,1} | 2 | {-1,1} |
| 1 | 2 | {-1} | 3 | {-3,-1} |
| 2 | 2 | {1} | 0 | {1,3} |
| 3 | 3 | {-3} | 3 | {-1} |
| 4 | 0 | {3} | 0 | {1,3} |
| 5 | 2 | {-1,1} | 2 | {-1,1} |
| 6 | 2 | {-1,1} | 2 | {-1,1} |

Each occupancy follows by substituting (2) in (3). The reference
return maps and inverse branches are

    T_A^6(u)=64u-80,      f_A(v)=(v+80)/64,
    T_B^6(u)=64u-64,      f_B(v)=(v+64)/64.             (4)

These are full interval branches, not claims inferred from a few
sampled periodic points. Starting at `f_A(v)` or `f_B(v)` with v in I,
the complete successive open ranges are:

| j | Branch A range | Branch B range |
| ---: | --- | --- |
| 0 | (81/64,163/128) | (65/64,131/128) |
| 1 | (93/64,47/32) | (125/64,63/32) |
| 2 | (17/16,35/32) | (1/16,3/32) |
| 3 | (29/16,15/8) | (29/16,15/8) |
| 4 | (1/4,3/8) | (1/4,3/8) |
| 5 | (5/4,3/2) | (5/4,3/2) |
| 6 | (1,3/2) | (1,3/2) |

Every range is contained in its stated open cell. The endpoint 3/2
in rows 5 and 6 is excluded; no boundary transition is being inferred.
The two starting intervals are disjoint and contained strictly inside I.

For completeness, each row of the range table can be obtained without
inequalities with approximate real numbers. Write the initial value as
`a*v+c`, with `(a,c)=(1/64,80/64)` or `(1/64,1)`. At each step use

    (a,c) -> (-2a, 2(1+d)-2c).                       (5)

Evaluating the affine expression at v=1 and v=3/2 gives the two
endpoints, reversing their order when a is negative. After six steps
(a,c)=(1,0), which also proves (4).

## 3. Infinite words, periodic denominators, and antipodal exclusion

The inverse maps in (4) contract by 1/64. For every infinite word over
{A,B}, its nested inverse images have a unique common limit. All limits
lie in the compact interval

    [64/63,80/63] inside I,                          (6)

because its endpoints are the fixed points of f_B and f_A and both
maps preserve this interval. Removing the initial symbol corresponds
to applying the appropriate six-column forward branch. Section 2
therefore gives a nonempty limiting occupancy at every column of
every such infinite reference itinerary.

Different words differ at some first branch, whose inverse images are
disjoint. There are consequently at least `2^q` distinct admissible
branch itineraries of length 6q. This is an exponential word-growth
statement about the formal limiting language. It supplies an entropy
lower bound `(log 2)/6` per column if entropy is defined using these
itinerary counts; it makes no distribution claim about actual roots.

For a periodic word of q branches, replace A by the base-64 digit 5
and B by 4, and let V be the resulting positive integer. Composing
the inverse maps gives

    u=(u+16V)/64^q,
    u=16V/(64^q-1).                                 (7)

Here the first branch is the most significant digit. At a return,
the preceding and current high first carries are both one; the
reference class is D. Its limiting modular coordinate is `x=u/4`.
Indeed the exact coordinate identity is
`2w=2r+c+2d+3 modulo N`; in class D, `(c,d)=(1,1)`
and `w=r+3`, so `w/N -> u/4` as `N=4m+9 -> infinity`.
Thus the reduced denominator of x is

    D=(64^q-1)/gcd(V,64^q-1),                        (8)

since x=4V/(64^q-1) and the denominator is odd. The period divides
6q. No assertion that its least period is exactly 6q is required.

There is a simple arithmetic obstruction to using any of these
periodic words as a complete qualifying reference cycle. All their
columns lie in cells 0, 2, or 3; none lies in cell 1. Every return
visits cell 2. Complementation sends u to `2-u` and exchanges cells
2 and 1. A reference orbit satisfying `g^(L/2)=-1` must contain each
point's complement. Hence none of these entire periodic reference
orbits is antipodal.

This excludes the displayed subsystem as a whole qualifying cycle.
It does not exclude a long finite block that shadows the subsystem,
an antipodal cycle elsewhere in the language, or survival on only the
usable half-arc. It also does not rule out finite-base perturbations
whose full itineraries leave these cells.

## 4. Antipodality and denominator coprimality are still insufficient

The following separate example starts at odd phase. Formulae (1)-(3)
give every transition, including the last return to the first row:

| j | u | Occupancy |
| ---: | ---: | --- |
| 0 | 8/13 | {-1,1} |
| 1 | 10/13 | {-1,1} |
| 2 | 6/13 | {1,3} |
| 3 | 14/13 | {-1} |
| 4 | 24/13 | {-3,-1} |
| 5 | 4/13 | {1,3} |
| 6 | 18/13 | {-1,1} |
| 7 | 16/13 | {-1,1} |
| 8 | 20/13 | {-3,-1} |
| 9 | 12/13 | {1} |
| 10 | 2/13 | {1,3} |
| 11 | 22/13 | {-3,-1} |

For each j, `u_(j+6)=2-u_j`, with indices modulo twelve. All twelve
reference values are distinct, so the least reference period is twelve.
Its denominator is 13, which is coprime to 15. Thus neither antipodality
alone nor its conjunction with denominator coprimality eliminates the
formal survivor language.

This is not a qualifying finite-base example. If its denominator were
used as N, then `13 != 5 modulo 16`, whereas the target valuation class
requires `N=4m+9=5 modulo 16`. Also `ord_13(-2)=12`; its group is all
nonzero residues modulo 13, so it contains 5 and violates positivity.
An exact order certificate is

    (-2)^12=1, (-2)^6=-1, (-2)^4=3 modulo 13,

and `(-2)^3=5 modulo 13`. Moreover `3/5=11 modulo 13` does not belong
to `K=<4>={1,3,4,9,10,12}`, so it also fails the odd-root membership
condition used below. The initial odd symbolic phase does not assert
an actual odd-root visit. There is no raw pulse-seed reachability
claim here. The example identifies the additional arithmetic work
needed after imposing antipodality; it does not refute extinction.

## 5. A signed-coset packing bound using actual odd-root membership

Now return to the finite arithmetic hypotheses. Put

    N=4m+9,  g=-2,  L=ord_N(g),  P=L/2,  K=<4> modulo N.

In the qualifying odd-root case, the frozen
[root cocycle](odd-pulse-root-arithmetic-cocycle.md) and
[root-window analysis](odd-pulse-root-window.md) give

    gcd(N,15)=1,  |K|=P,  -1 in K,  3/5 in K.         (9)

All fractions in (9) are unit residues modulo N. Let A,B be
nonnegative integers and suppose

    2*4^A*5^B<N.                                    (10)

Consider the positive integers

    n_(a,b)=4^a*3^b*5^(B-b),  0<=a<=A, 0<=b<=B.     (11)

They are pairwise distinct by unique prime factorization: the exponent
of 2 determines a, and that of 3 determines b. Modulo N,

    n_(a,b)=5^B * 4^a * (3/5)^b in 5^B K.            (12)

Each is at most `4^A*5^B<N/2`. The signed integers `+/-n_(a,b)`
are therefore pairwise distinct modulo N. For equal signs, a putative
collision would give a nonzero difference of absolute value less than
N divisible by N. For opposite signs it would give a positive sum
strictly less than N divisible by N. Both are impossible.
Since -1 is in K, all these signed residues lie in the single coset
`5^B K`, which has P elements. Therefore

    P>=2(A+1)(B+1).                                 (13)

This argument uses actual root membership in (9); it is not a
consequence of an arbitrary reference period or antipodal symmetry.
It does not require N to be prime or a full factorization of N.

One exact consequence uses `R=floor(sqrt(P/2))`. If `N>2*20^R`,
then (10) holds with A=B=R, and (13) would give
`P>=2(R+1)^2>P`, a contradiction. Hence

    N<=2*20^floor(sqrt(P/2))
      =2*20^floor(sqrt(L/4)).                        (14)

In particular, a fixed orbit length permits only bounded N in the
actual odd-root class. A family with N tending to infinity needs L
at least on a logarithmic-squared scale; (13) is the more flexible
exact statement. This remains far below the power-of-N orbit lengths
covered by the long-orbit theorem and does not close that gap.

## 6. Weighted packing and two related unfinished routes

The rectangular maximum in (10) wastes some available small integers.
For any fixed B>=0, retain all pairs

    S_B(N)={(a,b): a>=0, 0<=b<=B,
                     2*4^a*3^b*5^(B-b)<N}.         (15)

This is a finite set. The proof of (12)-(13), with no other change,
gives

    P>=2*|S_B(N)|.                                  (16)

Its size can be evaluated with integer comparisons and multiplication
by four, without approximate logarithms. For N=6661, B=3, the four
per-b row counts are 3,3,4,4. Thus (16) gives P>=28. The rectangular
choice A=2, B=3 gives only P>=24. The actual known qualifying value is
P=1110; these small counts illustrate the packing, not near-sharpness.

There is also a whole-group version. Since `-1 in H=<-2>`, the unit 2
belongs to H. If `3/5 in H` (either root parity), then

    2*2^A*5^B<N  implies  L>=2(A+1)(B+1).             (17)

Use `2^a*3^b*5^(B-b)` in the same proof. No odd-root conclusion is
being extracted from the weaker hypothesis of (17).

A separate exact restriction starts with `h=P/2`, which is odd,
and a root relation `3*4^j=epsilon*5 modulo N`, where epsilon is
one or minus one. Because `4^h=-1`, raising that relation to h yields

    N divides gcd(4^h+1, (-1)^j*3^h-epsilon*5^h).     (18)

Equation (18) is valid, but no elementary uniform bound on this gcd
strong enough for extinction has been obtained here. Merely displaying
the gcd is not an upper bound on its growth. Likewise (13)-(17)
do not force a lethal occupancy word or control the order of visits
inside the critical half-arc. These are retained as necessary
arithmetic constraints and explicit unfinished approaches.

## 7. Reproduction and next mathematical dependency

Run

    python3 -B scripts/odd-pulse-short-orbit-symbolic-controls.py

The companion checks entire affine branch intervals using rational
arithmetic, every displayed occupancy transition, selected periodic
words and their denominators, the twelve-cycle and its antipodal
identity, and the signed packing on the single known modulus 6661.
Its report is `results/odd-pulse-short-orbit-symbolic-controls.json`.
The proofs for arbitrary branch words and arbitrary N are the arguments
above, not extrapolations from those controls.

A proof of short-orbit extinction still needs a link from actual
root membership and the critical-seed history to a forbidden occupancy
word or an unavoidable boundary obstruction. Eliminating only a
few attractive periodic limiting examples cannot supply that link.
