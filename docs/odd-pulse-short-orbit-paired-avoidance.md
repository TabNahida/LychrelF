# Paired avoidance survives positivity and the required odd half-period

## Result and scope

Let F be the [robust four-interval fatal region](odd-pulse-robust-interval-union.md)
with memory budget S=m/16. The actual odd-root problem requires the
single coset `3K=5K`, where `K=<4> modulo N`; replacing it by two
separate avoiding cosets is too weak, even after imposing the other
main arithmetic conditions.

Here is an unbounded explicit obstruction to that relaxation. For

    h=25u,   u positive and odd,   5 does not divide u,
    N=(4^h+1)/125,   m=(N-9)/4,   K=<4> modulo N,    (1)

the following statements all hold:

* `N=5 modulo 16`, `gcd(N,15)=1`, and all prime divisors of N are
  one modulo four.
* `ord_N(4)=2h=2 modulo four`, `4^h=-1`, and
  `ord_N(-2)=4h=4 modulo eight`.
* `5 not in <-2>`, so the usual stationary-positivity condition holds.
* Both full unit cosets `231K` and `385K` avoid F. They are the
  `3*77` and `5*77` translates of the same base coset; their paired
  coordinates satisfy `5x=3y modulo one` at every step.
* Nevertheless `3/5 not in K` and `77 not in K`. The two cosets are
  different, and neither argument constructs the actual critical
  coset from a root relation.

Thus odd antipodal period, positivity, the modulus congruence, and the
bounded carry relation between paired coordinates do not make a
paired-avoidance relaxation empty. The missing same-orbit condition
is essential. This does not refute an encounter theorem for the actual
coset `3K=5K`, does not construct a raw pulse path, and does not prove
or disprove uniform odd-root extinction or ordinary Lychrel existence.

The baseline is `results/conductor_pulse_checkpoint_verification.json`,
SHA-256 `69ebc8ef9fbbc81bdea6cc2e8d95a8b7d7d2835eb2a73ff9a286c8b88e5c3bc6`.
Only this new package is written. No frozen file, overview, old suite,
or broad base scan is changed or rerun.

## 1. A finite graph for the paired relaxation

The [previous cover attempt](odd-pulse-short-orbit-cover-attempt.md)
proved that F/N is contained in the closed limiting set

    F_infinity=[113,175]/1024 union [337,399]/1024
                union [625,687]/1024 union [849,911]/1024. (2)

Put `T(z)=4z modulo one`. To require both `3T^j(z)` and `5T^j(z)`
to avoid (2), remove the closed set

    H=union over a in {3,5}, 0<=k<a, [l,r] in F_infinity
           of [(l+k)/a,(r+k)/a].                    (3)

This is a single-coordinate version of a paired digit/carry
relaxation. If `x_j=3T^j(z) modulo one` and
`y_j=5T^j(z) modulo one`, then `5x_j-3y_j` is an integer. With
`a_j=floor(4x_j)` and `b_j=floor(4y_j)`, its exact update is

    k_(j+1)=4k_j-5a_j+3b_j.                        (4)

However, (4) does not imply that the two coordinate sequences are
rotations of one another. That extra requirement is precisely what
`3K=5K` supplies in the actual problem.

There is a finite exact partition for (3). Start with all its endpoints
and with 0,1/4,1/2,3/4,1; adjoin every forward image under T. This
process terminates: after five multiplications by four every endpoint
has denominator dividing 3 or 5, whose subsequent orbits are finite.
Between consecutive endpoints T is affine, and its image endpoints
again belong to the partition. Retain an open atom if its midpoint
is outside H; the entire atom is then outside H. Draw an edge to
each retained atom contained in its image.

Exact rational construction gives 167 partition endpoints, 102
retained open atoms, and 244 directed edges. The cyclic strongly
connected components have 70, 2, and 2 vertices. The 70-vertex
component is invariant under z -> 1-z. Every one of its vertices
has an odd-length directed path to its complementary atom. Thus
adding an odd antipodal half-period does not eliminate this relaxed
graph.

These are finite graph statements, not a classification of every
boundary orbit: partition endpoints are deliberately excluded from
the graph. The witnesses below are interior rational points and are
checked directly; their proof does not depend on treating a boundary
as an open atom or on assuming an arbitrary graph cycle is an actual
root cycle.

## 2. From an antipodal graph path to a rational witness

For a length-h path, let its branch digits be d_0,...,d_(h-1) and
let A be their base-four integer. On its cylinder,

    T^h(z)=4^h*z-A.

Imposing `T^h(z)=1-z` gives

    z=(A+1)/(4^h+1).                               (5)

The `+1` is necessary; a fixed-point equation without it would solve
the wrong return condition. A prescribed open-atom path must still
be checked at this rational point. Once the point is interior, the
complemented path supplies the second half of its cycle because H
is antipodally symmetric.

A bounded residue-constrained path search at h=25 sought `A+1`
divisible by 125. An initial witness had `A+1=5125=125*41`, reducing
to denominator 219687786701, which is 13 modulo sixteen. It therefore
failed the required modulus congruence. Retaining a nonzero residue
modulo 41 instead yields

    A+1=9625=125*77,
    z=77/9007199254741.

The length-25 base-four word for A=9624 is

    0000000000000000002112120.                      (6)

There are eighteen leading zeroes. This is a bounded symbolic
construction, not a scan across bases or tail seeds. The next sections
replace the single witness by a proof for the entire family (1).

## 3. Modulus, exact orders, and unit conditions for the family

For odd h, the elementary lifting identity gives

    v5(4^h+1)=v5(4+1)+v5(h)=3.                     (7)

Here h=25u and 5 does not divide u. One way to verify the special
case used in (7) is to note that raising an integer congruent to -1
modulo five to the fifth power increases the valuation of its sum
with one by exactly one; the quotient factor is five modulo 25.
Raising it to an odd power coprime to five leaves the valuation
unchanged. Apply the first observation twice and then the second
with exponent u. Thus N is an integer coprime to five. Also
`4^h+1=2 modulo three`, so N is coprime to three.

Since `4^h+1=1 modulo sixteen` and the inverse of 125 modulo sixteen
is five, N is five modulo sixteen. Every odd prime divisor p of N
has `(2^h)^2=-1 modulo p`, so p is one modulo four. In particular
7 and 11 do not divide N, and 77,231,385 are units modulo N.

Let P be the order of four. The relation `4^h=-1` implies
`P=2d`, where d divides h. Because h is odd, `4^d=-1` as well.
If d<h then `d<=h/3`. On the other hand, for h>=25,

    N=(4^h+1)/125 > 4^(h-4)+1 > 4^d+1.             (8)

The first inequality follows from
`131*4^(h-4)>124`; the second uses `d<=h/3<h-4`.
This contradicts `N divides 4^d+1`. Therefore `P=2h` exactly.
Since `(-2)^2=4` and P is even, the order of -2 is `2P=4h`.

In particular the first family member has

    h=25, N=9007199254741, P=50, L=100.

No primality or factorization of this large modulus is needed.

## 4. Uniform stationary positivity by bounded quotients

Let `H=<-2> modulo N`. Since `(-2)^(2h)=-1`, H contains both -1
and 2, and every element has a representative `+/-2^j` with
`0<=j<2h`. Suppose `5 in H`. There would be a sign epsilon and
an integer q satisfying

    2^j=qN+epsilon*5,   0<=j<2h,   0<=q<=62.       (9)

The quotient is nonnegative because `2^j-epsilon*5>-N`, and its
upper bound follows from
`(2^(2h-1)+5)/N=62.5+4.5/N<63`.
Using `125N=2^(2h)+1`, equation (9) gives

    125*2^j=q*2^(2h)+q+625*epsilon.

Thus `2^j` divides the nonzero integer `q+625*epsilon`, whose
absolute value is at most 687. If j>=10 this is impossible.
If j<=9, then `2^j<=512<N-5`, and no power of two equals five,
so (9) is impossible in that case too. Hence `5 not in H` for
every member of (1).

This argument is a finite quotient restriction inside an unbounded
family. It does not enumerate the 4h powers of a large modulus.

## 5. Two full avoiding cosets, with a uniform rational margin

Write `M=4^h+1=125N` and start at

    z=77/N=9625/M.

For a in {3,5}, and `0<=j<h`, put r=h-j. The exact identity is

    a*4^j*z=a*9625/4^r - a*9625/(4^r*M).           (10)

For r=1,...,9, the first term has the following fractional parts:

| r | a=3 | a=5 |
| ---: | ---: | ---: |
| 1 | 3/4 | 1/4 |
| 2 | 11/16 | 13/16 |
| 3 | 11/64 | 61/64 |
| 4 | 203/256 | 253/256 |
| 5 | 203/1024 | 1021/1024 |
| 6 | 203/4096 | 3069/4096 |
| 7 | 12491/16384 | 15357/16384 |
| 8 | 28875/65536 | 48125/65536 |
| 9 | 28875/262144 | 48125/262144 |

Every entry is outside (2). The minimum distance of these eighteen
entries from the closed region is

    delta=113/1024-28875/262144=53/262144.           (11)

This is positive; the nearby value at r=9 must not be rounded into
the hole. The subtracted error in (10) is bounded by

    0<a*9625/(4^r*M)<=48125/(4M)<2^(-36)<delta,     (12)

because h>=25, `M>2^50`, and `48125<2^16`.
It cannot cause a wrap through zero: the first fractional part is
at least `1/4^r`, whereas the error is smaller than `1/4^r` since
`a*9625<M`. Subtracting (12) therefore keeps every listed entry
outside (2).

For r>=10 the whole first term, before reduction, satisfies

    0<a*9625/4^r<=48125/4^10<113/1024.

The exact value in (10) remains strictly positive and below the
first hole. This covers every j in the first half-period. Since
`4^h=-1 modulo N`, the second half consists of the complements of
the first-half points. Region (2) is antipodally symmetric, so the
second half avoids it too.

Thus `231K` and `385K` avoid the entire limiting region. The finite
containment in Section 1 proves avoidance of the actual finite F.
This is a proof for all h in (1), not an extrapolation from the
first modulus or from the graph component sizes.

## 6. The two exact missing memberships

The actual root relation fails for every member of the family.
Suppose `3/5 in K`; equivalently there is a power with
`3*4^j=5 modulo N`. Reducing its exponent using `4^h=-1`, write

    3*4^j=qN+epsilon*5,
    0<=j<h,  epsilon in {-1,1}, 0<=q<=93.           (13)

The quotient bound follows from
`(3*4^(h-1)+5)/N=93.75+4.25/N<94`, and the nonnegativity argument
is the same as before. Multiplying (13) by 125 gives

    375*4^j=q*4^h+q+625*epsilon.

The nonzero integer `q+625*epsilon` has absolute value at most 718.
Therefore j>=5 is impossible, since it would be divisible by
`4^j>=1024`. For j<=4, `3*4^j<=768<N-5` and none of these numbers
equals five, so (13) is impossible as well. This proves `3/5 not in K`.

Also `77 not in K`. Otherwise the analogous reduction gives

    4^j=qN+epsilon*77,  0<=j<h, 0<=q<=31,
    125*4^j=q*4^h+q+9625*epsilon.

For j>=7 the nonzero right remainder has magnitude at most
9656, less than `4^j`. For j<=6, the powers are at most 4096,
are different from 77, and are less than N-77. Both cases are
impossible. Thus the initial factor 77 cannot be erased by a phase
shift of the critical orbit.

The family consequently fails both identifications needed to turn
the paired witness into the actual critical/root orbit. These
failures are proved uniformly, rather than left as untested caveats.

## 7. The actual critical coset does meet F in this family

There is an additional useful control on the interpretation. For the
actual numerator three, take j=h-5 and let

    y=3*4^(h-5)=(375N-3)/1024.                     (14)

This is an integer between zero and N. The finite -A interval is

    [ceil((337N+551)/1024), floor((399N-135)/1024)].

Equation (14) lies inside it whenever `38N>=554` and `24N>=132`,
both immediate here. Thus `3K` really does meet F, despite the
avoiding cosets `231K` and `385K`. The visit is at relative even
phase `2+2j=P-8`, within the usable three-column start range.
For the negative critical coordinate -3, antipodal symmetry gives
the same conclusion. This is a region encounter statement; no raw
tail or applicable memory budget is inferred solely from it.

This explicit hit prevents interpreting the construction as a
counterexample to a theorem specifically about the critical coset.

## 8. A same-orbit arithmetic restriction retained for the next step

For a genuine odd-root instance, let h=P/2 be odd. The relation
`3*4^j=5 modulo N`, raised to h, implies

    N divides G_h^- or N divides G_h^+,
    G_h^-=gcd(4^h+1,3^h-5^h),
    G_h^+=gcd(4^h+1,3^h+5^h).                     (15)

The choice of sign is the parity of the single global exponent j.
The two numbers in (15) are coprime: a common divisor would divide
both `2*3^h` and `2*5^h`, while `4^h+1` is odd. Neither contains
three or five. Therefore one cannot assemble an admissible modulus
by taking factors from both signs independently; global exponent
parity forbids that CRT shortcut.

For the first paired witness h=25 both gcds in (15) are exactly
one. Section 6 is stronger for the displayed family because it
proves ratio exclusion for every allowed h without computing these
large gcds. In general (15) remains only necessary: divisibility by
one gcd is not a proof of actual subgroup membership, positivity,
or a fatal-region encounter. No general growth bound on these gcds
is claimed.

## 9. The concurrent four-column extension defeats this obstruction

The [new short-memory theorem](odd-pulse-short-memory-fatal-words.md)
uses a larger region F4 and the time-dependent budget

    S=S_L=2(P-8)-3+4 floor((P-10)/3)<20h/3.

The family above does **not** avoid this new certificate. In the
231K coset take j=h-9 and

    y=231*4^(h-9),
    262144*y=28875N-231.                           (16)

This is between zero and N. The new C interval has real endpoints

    (7N+4S+41)/64,   (23N-4S+1)/128,

with ceil and floor rounding for integer residues. Equation (16)
lies between these endpoints exactly when

    203N>=16384S+168167,
    18229N>=8192S-2279.                            (17)

Both inequalities hold uniformly here. Indeed for h>=25,
`N>2^h>=1024(h+1)`: the first follows from `2^h>125`, and the
second holds at 25 and persists by doubling. Together with
`S<20h/3`, this proves (17), and also `N>=36S+105`, equivalently
`m>=9S+24`. The corresponding even phase is

    2+2j=P-16,

inside the usable start range for four columns. Thus the entire
paired family is caught by the new time-dependent region before
the endpoint, whenever the reference and incoming paths meet the
local theorem's other premises.

This comparison matters: the unbounded avoidance statement concerns
the older fixed-budget F only. It must not be presented as an
obstruction to the newly expanded four-column region. The exact
old-model graph and same-orbit warning remain valid, but the new
fatal words remove this particular family.

## 10. Reproduction and remaining task

    python3 -B scripts/odd-pulse-short-orbit-paired-controls.py

The companion reconstructs the finite open-atom graph using exact
fractions, checks the digit word, all eighteen dyadic entries and
their margin, and verifies the three selected family members
h=25,75,175. It tests their complete small-order cosets, both missing
memberships, positivity, the critical hit (14), and the new-region
hit (16). This is a
bounded control of the written unbounded proof, with no raw carry
replay or search over a range of bases.

For the older F, the unresolved covering problem must force the two
avoiding words to be rotations of one another with the actual critical
numerator, or use an equally strong arithmetic consequence. For the
larger F4, its own remaining avoidance language must be studied;
the family in this note no longer supplies an obstruction.
