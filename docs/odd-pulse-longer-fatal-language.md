# Longer fatal words: exact decay, finite-base clearance, and surviving antipodal families

## Results and boundary of the argument

Longer words provide a stronger structural description than a succession
of finite scans. This note proves:

1. The complete limiting occupancy language has an exact four-state
   recurrence. Its surviving reference set has measure zero, with an
   explicit exponential bound and a dimension bound strictly below one.
2. The clearance theorem transfers that decay to an explicit finite-base
   counting bound, including all possible earlier boundary histories.
   When the incoming memory budget is o(m), the possible reference
   starts for increasingly long survivors have density tending to zero.
3. Nevertheless an explicit unbounded family of complete-occupancy
   antipodal cycles survives every finite fatal-word test. Its moduli
   have the correct congruence, order parity, and positivity. They fail
   the actual odd-root membership condition uniformly.

Thus full occupancy and arbitrarily long words still do not remove the
need for actual root arithmetic and the critical seed. Sparse survival
is not a proof that a specified multiplicative orbit avoids that sparse
set. No qualifying odd-root counterexample, actual seed path, unrestricted
termination theorem, or ordinary Lychrel construction is claimed.

The frozen baseline is
`results/short_orbit_pulse_checkpoint_verification.json`, SHA-256
`f29d549c844fd99ff49e829c715bba5ad60acd1ebf3360076b24649a3ec9061e`.
Only new files are written; no inherited proof, report, overview, or
test suite is changed or replayed.

## 1. The full limiting occupancy system

Use the [reviewed clearance model](odd-pulse-short-memory-fatal-words.md).
The reference variable u lies in (0,2), with

    T(u)=2(1+floor(u))-2u.

Cell i is (i/2,(i+1)/2), and its legal height set is

    G_0={1,3}, G_1=G_2={-1,1}, G_3={-3,-1}.

At phase parity p and cell i, put d=floor(i/2) and

    K=1-3d at even phases, K=d-1 at odd phases.

The complete subset update, including both output choices, is

    H'={2K+2beta-h: h in H, beta in {0,1}} intersect G_(i'). (1)

The next cell is 2 or 3 when i is even, and 0 or 1 when i is odd.
Every such choice corresponds to a full open half-cell inverse branch
of T. Hence a depth-k cell itinerary has length 2^(-k-1) in u.
Dyadic endpoints are excluded from this limiting calculation and are
retained separately in the finite-base clearance bound below.

Complementation sends (i,H) to (3-i,-H), preserves phase parity, and
commutes with (1). It is enough to keep the following six types in
cells zero and one, reflecting cells three and two to them:

    A=(0,{1}), B=(0,{3}), BF=(0,{1,3}),
    D=(1,{-1}), C=(1,{1}), CF=(1,{-1,1}).

Here F in a type name means full occupancy; it is unrelated to a fatal
region. Direct substitution in (1) gives this complete one-column table.
A plus sign means two distinct reference branches; omitted branches die.

| Source type | Even to odd types | Odd to even types |
| --- | --- | --- |
| A | D | BF+C |
| B | A+CF | B |
| BF | A+CF | BF+C |
| D | B | A+CF |
| C | BF+C | D |
| CF | BF+C | A+CF |

For example, an even cell-zero height one can reach only cell two,
with height one. Reflection turns that into type D. Each table entry
is checked in the companion against the unreduced 24 states, so the
reflection never identifies two branches without retaining their count.

## 2. An exact four-state recurrence for every word length

Count surviving continuations of length 2q from an even phase. At q=0
each nonempty occupancy has one empty continuation. After two columns
the rows for B and BF coincide, as do those for C and CF. Therefore
the counts are exactly governed by

    (A_0,B_0,D_0,C_0)=(1,1,1,1),
    A_(q+1)=A_q+C_q,
    B_(q+1)=A_q+B_q+2C_q,
    D_(q+1)=B_q,
    C_(q+1)=B_q+D_q+C_q.                          (2)

In matrix form the four rows, in this order, are

    M = [1 0 0 1]
        [1 1 0 2]
        [0 1 0 0]
        [0 1 1 1].                               (3)

Define U_q=B_q+C_q. The four initial full cells have counts B,C,C,B,
so there are exactly 2U_q surviving depth-2q cylinders. Their total
length inside the u-domain (0,2) is exactly

    mu_q=U_q/4^q.                                (4)

The determinant identity

    det(zI-M)=z^4-3z^3+z^2-2z+1

gives the scalar recurrence

    U_(q+4)=3U_(q+3)-U_(q+2)+2U_(q+1)-U_q,
    U_0,U_1,U_2,U_3=2,7,20,57.                   (5)

Thus the next counts are 163,465,1326. Equation (5) is an all-length
identity obtained from the finite transition table, not a recurrence
guessed from those numbers. The companion checks the polynomial matrix
identity directly with integers.

For a useful bound requiring no approximate eigenvalue, take

    v=(19,48,17,35), Mv=(54,137,48,100),
    7Mv<=(380,960,340,700)=20v.                   (6)

Since the all-ones vector is at most v/17, positivity of M gives

    U_q <= (83/17)*(20/7)^q,
    mu_q <= (83/17)*(5/7)^q.                     (7)

The indefinitely surviving limiting set consequently has Lebesgue
measure zero. Covering it by its 2U_q cylinders of length
1/(2*4^q) also proves the Hausdorff dimension upper bound

    dim <= log(20/7)/log 4 < 1.                   (8)

No optimality of this bound is claimed. In particular, measure zero
does not mean that the set is empty or that an arithmetic orbit cannot
lie in it; Section 5 gives explicit nonempty cycles.

## 3. Transfer to a finite-base count, including boundary neighborhoods

Fix an even start, an incoming budget S>=1, and k=2q columns. For
each integer starting reference r, put u_0=r/m and let v_j=T^j(u_0).
The reviewed clearance theorem applies whenever, for every j<=k,

    dist(v_j,(1/2)Z)>epsilon_j,
    epsilon_j=(S+2j+2+4(2^j-1))/(2m).             (9)

It then retains every earlier raw history, excludes all ordinary and
exceptional contacts inside this window, and transfers (1) exactly as
a necessary occupancy update. The exponential term in (9) is the
reference perturbation allowance; it must not be dropped for long words.

Consider one fixed choice of the initial low reference carry c. Count
only r in {1,...,2m-1} for which the reference window is usable and
there exists an incoming raw history with |s|<=S surviving k columns.
Such r belong either to a surviving limiting cylinder or to a failed
clearance guard. A limiting cylinder contains at most
floor(m/2^(k+1))+1 grid points. There are 2U_q such cylinders.

For guard j, the identity T^j(u)=(-2)^j u modulo two gives

    dist(v_j,(1/2)Z)<=epsilon_j
      iff dist(u_0,2^(-j-1)Z)<=epsilon_j/2^j.

There are 2^(j+2)+1 relevant centers in [0,2], at most 5*2^j.
Each corresponding closed interval contains at most
2m*epsilon_j/2^j+1 grid points. Summing these upper bounds, with
overlaps deliberately allowed, gives

    B_k(S) <= 5(k+1)(S+k-2)+50*2^k-25.           (10)

Indeed the sum of the guard numerators in (9) is
(k+1)(S+k-2)+4(2^(k+1)-1). Therefore the number of possible raw
surviving reference starts is at most

    2U_q*(floor(m/2^(k+1))+1)
      +5(k+1)(S+k-2)+50*2^k-25.                  (11)

Taking the minimum with 2m-1 is harmless. This counts all actual raw
histories with the stated incoming budget, not just switch-free histories
before the window. A boundary is never declared impossible without a
guard: all failed guards are included in the error term. Counting both
initial c values can at most double (11).

One asymptotic consequence is exact and useful. Suppose S=S_m=o(m).
Choose even k=k_m tending to infinity with

    k <= (log_2 m)/2,
    k <= sqrt(m/(S_m+1)).                          (12)

Such a choice exists because both upper bounds tend to infinity.
Divide (11) by m. Its main term tends to zero by (7). The remaining
cylinder term is o(1), since U_q is bounded by a constant times
2^k<=sqrt(m). Also k*S_m/m<=sqrt(S_m/m), k^2/m tends to zero,
and 2^k/m<=1/sqrt(m). Thus the density of possible surviving starts
tends to zero.

For the short-orbit application, the frozen bound
S=F(t)=2t-3+4floor((t-2)/3) is O(L) on the critical half-arc.
When L=o(m), this supplies exactly the small-memory hypothesis.
It still does not force the prescribed critical coset to visit a
fatal cylinder. A sparse exceptional set can contain an entire short
orbit, so using (11) as an equidistribution statement would be invalid.

## 4. An explicit hierarchy of longer fatal words

There are fatal words of arbitrarily large first extinction time in
the limiting model. The two-column branch

    cells 0 -> 3 -> 0,
    heights {1,3} -> {-1} -> {1,3},
    T^2(u)=4u

is a full return on sufficiently small positive u. The four-column
word starting at 9/64 is

    cells 0 -> 3 -> 1 -> 1 -> 0,
    heights {1,3} -> {-1} -> {1} -> {1} -> empty.

Consequently the start

    u_a=9/(64*4^a), a>=0,

first dies after exactly 2a+4 columns. Its first a two-column blocks
return the full initial occupancy, and the final four columns are the
displayed fatal word. The complete open cylinders are obtained by
scaling (1/8,5/32) by 4^(-a), with their internal dyadic endpoints
handled by clearance when transferring to a finite base.

The companion constructs literal full-fiber raw extinction certificates
for selected six- and eight-column instances, with all guard margins
checked exactly. These illustrate the all-length compiler; they do not
suggest a universal bound on the number of columns before extinction.

## 5. Full-occupancy antipodal cycles with the main arithmetic restrictions

Here is a stronger obstruction to a universal word-cover argument.
Choose

    k>=0, k!=4 modulo five,
    a=6+50k, H=7+3a=25+150k,
    N=(4^H+1)/125,
    n=(53N+391)/252.                              (13)

Then n is a unit integer modulo N. Starting at odd phase with
u_0=4n/N and full occupancy {-1,1}, the limiting dynamics has an
antipodal full-occupancy cycle of exact length 4H. Its half-cycle
has length 2H=2 modulo four. The modulus satisfies N=5 modulo
sixteen, gcd(N,15)=1, and the stationary-positivity condition
5 not in <-2>. Nevertheless 3/5 not in <4> for every member.

The construction uses three explicit affine branches. The source cells
listed in a branch determine its columns; the final cell is separate.

| Branch | Source cells | Final cell | Affine map |
| --- | --- | --- | --- |
| Prefix | 1,0 | 2 | 4u-2 |
| Repeated block | 2,2,2,2,3,0 | 2 or 3 | 64u-86 |
| Suffix | 3,1,0,3,1,0,2,2,3,0,3,0 | 2 | 4096u-6366 |

The prefix sends full cell-one occupancy to {1} in cell two. A
repeated block ending in cell two sends either {1} or {-1,1} to
{-1,1}. The last block ends in cell three with occupancy {-1}.
The suffix sends that to full {-1,1} in cell two. These claims use
the full update (1), not a hand-selected subset of output choices.

The inverse repeated branch maps cell two into cell two, and also
maps cell three into cell two for the last block. The inverse suffix
maps cell two into cell three; the inverse prefix maps cell two into
cell one. Exact affine interval propagation verifies every intervening
cell. Therefore the prefix, a repeated blocks, and suffix form a full
branch from a subinterval of cell one onto cell two. Its length is

    ell=2+6a+12=14+6a=2H.

The equation T^ell(u)=2-u has a unique point in that branch: compose
its contracting inverse with u -> 2-u on cell one. All intervals
are strict, so the point and its orbit avoid half-cell endpoints.
Complementing the whole half-path supplies the other half, with the
same phase parity and negated height sets. Hence the complete occupancy
returns to its full starting set after 2ell columns.

## 6. Exact arithmetic of the antipodal family

Put M=2^ell+1=16384*64^a+1=4^H+1. Composing the three affine
maps above can be checked without expanding a long itinerary. Write
P(u)=4u-2, R(u)=64u-86, and Q(u)=4096u-6366. Then

    R^a(v)=64^a*v-86*(64^a-1)/63,
    Q(R^a(P(u)))
      =16384*64^a*u-(868352*64^a+48802)/63.

Solving Q(R^a(P(u)))=2-u therefore gives

    x=u_0/4=(217088*64^a+12232)/(63M)
             =(53M+48875)/(252M).                (14)

The first numerator is divisible by 63 because 64^a=1 modulo 63
and 217088+12232=63*3640. Also gcd(M,63)=1: M=2 modulo three,
and H=1 modulo three gives M=5 modulo seven.

For k in (13), H=25(1+6k), with 1+6k odd and coprime to five.
Thus v5(M)=3. The identity

    48875=125*17*23

now determines the reduced denominator in (14). The prime 23 cannot
divide M because -1 would be a square modulo 23. The prime 17 cannot
divide M either: the order of four there is four, and an odd H cannot
give its exponent-two value -1. Since M is odd and coprime to 63,
the exact cancellation in (14) is by 125 from the M factor. This
proves that x=n/N with the integer unit n in (13).

The [reviewed paired-family arithmetic](odd-pulse-short-orbit-paired-avoidance.md)
applies to these moduli because H=25u with u odd and coprime to five.
It proves without factorization of N that

    ord_N(4)=2H, ord_N(-2)=4H, 4^H=-1,
    N=5 modulo sixteen, gcd(N,15)=1,
    5 not in <-2>, 3/5 not in <4>.                (15)

For clarity, the exact-order proof excludes a proper odd divisor of H
by comparing N with 4^(H/3)+1. The two nonmembership proofs bound
the quotient of a power by N, then force a nonzero integer of magnitude
at most 687 or 718 to be divisible by a larger power of two. No
primality assumption or untested large discrete logarithm is used.

Since n is a unit, the coordinate orbit has exact period 4H under -2.
The u itinerary has the same least period directly: T acts as
multiplication by -2 on u/2 modulo one, and u_0/2=2n/N has unit
numerator. The antipodal K exponent is H, which is odd, exactly as
required by the target order class.

At k=0 the concrete values are

    N=9007199254741, n=1894371271832,
    H=25, ell=50, full period=100.

The initial occupancy is full and the update is complete, so this
cannot be dismissed as a single selected height path hidden inside a
larger fatal frontier. At any point on the cycle, starting with the
entire legal G-cell only enlarges its retained nonempty occupancy.
Consequently no fatal-word test of any finite length can kill this
limiting reference cycle.

## 7. What the surviving family does and does not rule out

The family proves that positivity, the correct modulus congruence,
odd antipodal K exponent, and full limiting occupancy do not jointly
force mortality. It supplies an unbounded obstruction, beyond the
earlier isolated denominator-13 example. Increasing a finite word
length cannot close this relaxed problem.

Its actual root ratio fails, so it is not a counterexample about the
critical/root coset. Its limiting heights are not asserted to be
integer raw paths for the finite base, and its starting memory is not
identified with the critical seed. The clearance theorem above transfers
fatality under its guards; it is not silently used in the reverse
direction to turn these limiting survivors into raw existence proofs.

The two results of this note therefore coexist: almost every limiting
reference dies at an exponentially controlled rate, while explicit
arithmetic cycles can remain in the exceptional set forever. The
remaining proof must use the same-orbit root condition or an equally
strong property of the actual critical history.

## 8. Reproducible controls

```sh
python3 -B scripts/validate_odd_pulse_longer_fatal_language.py
```

The companion checks the entire finite transition table, matrix identity,
positive-vector certificate, selected exact cylinder counts and clearance
grid bounds, literal six/eight-column raw examples, all affine branch
intervals of the surviving construction, and three selected family
members. The unbounded claims follow from the displayed recurrences,
induction, and formulas. No old suite, archived scan, or broad search
over bases is rerun.
