# Boundary contacts and a sublinear exceptional-history bound

## Result and scope

This note strengthens the signed exceptional-correction bound for a
critical pulse on a qualifying odd-base stationary reference. It proves
two global restrictions that were absent from the eight-state carry
potential:

1. Consecutive normalized boundary contacts can occur only at explicitly
   listed reference coordinates. There are at most two candidate columns
   in the critical half-arc, independently of the outer path.
2. If consecutive exceptional visits are k columns apart, their starting
   reference coordinate solves a congruence with an integer right-hand
   side of magnitude at most 14k+10. Counting such coordinates gives an
   exceptional-event bound that is uniformly o(n) over any nonrepeating
   reference segment of n columns. In the 6661 prime-power family it has
   a sharper explicit arithmetic form.

These are necessary constraints on actual raw histories, including all
ordinary boundary contacts. No scalar existence quotient is assumed
after a boundary. They do not by themselves prove extinction at an odd
signed-root visit, nor critical-seed reachability of a local witness.

## 1. Definitions and imported identities

Let b=2m+1, m>=27, m=3 modulo four, and N=4m+9. A qualifying reference
has coordinate w_t with w_(t+1)=-2w_t modulo N and ordinary carry state
(c_t,d_t,r_t), satisfying

    2w_t=2r_t+c_t+2d_t+3 modulo N.

Write D=d_(t+1). On the interior reference interval used by the frozen
critical-pulse reduction, the two possible outer outputs are y=C+beta*m,
beta in {0,1}, with

    C=3m+1-md-r-c-D                 (t even),
    C=m-1-r+(3m+2)d                 (t odd).         (1)

The ordinary coordinate classes are A=(0,0), B=(0,1), C=(1,0),
D=(1,1), with respectively

    r=w-2m-6, w-2m-7, w-2, w-3.

For an actual raw outer row (a,d_outer,e,f,p), put rho=p+e-f. A raw
column has target low carry E and switch z=E-f, and obeys

    rho+rho'=y+(b+1)z.                              (2)

The only exceptional values are rho=-1 and rho=b. A nonzero switch
enters one of these, with z=-1 and z=1 respectively. Every edge into
an ordinary value 0,...,2m has z=0. The set of all normalized boundary
values is Bdry={-1,0,2m,b}.

The [lifted-memory theorem](odd-pulse-lifted-memory.md) and
[signed-switch potential](odd-pulse-critical-root-cocycle.md) give

    s_t=s_t^0+4Z_t,
    Z_t=sum_(j=2)^(t-1) (-1)^(t-1-j)z_j,
    |Z_t|<=floor((t-2)/3).                          (3)

The seed at phase two is ordinary. Exceptional target visits therefore
count the nonzero terms in (3), so |Z_t| is also at most their number.
The present note bounds that number using the reference arithmetic.

## 2. Complete consecutive-boundary classification

The inner alphabet has C in [0,m-1] or [2m+1,3m]. In particular neither
C nor C+m equals 2m. Using (2), digit bounds, and the endpoint exchange
gives exactly the following possible boundary-to-boundary pairs:

| C | Output y | Source rho | Target rho' |
| --- | --- | --- | --- |
| 0 | 0 | 0 | 0 |
| m-1 | 2m-1 | -1 | 2m |
| m-1 | 2m-1 | 2m | b |
| b | b | 0 | -1 |
| b | b | b | 0 |
| 3m | 4m | 2m | 2m |

For completeness, all other formal boundary pairs either require the
omitted output 2m or an output outside [0,4m]. This proves the tentative
four-value list {0,m-1,2m+1,3m} is exhaustive under the inner alphabet.
Existence for a particular incoming raw fiber still needs its carries.
The following exact rules supply them and remove that ambiguity.

Use S(a,d)=(d,a), and write a target by its first pair, (E,F), and p'.
The input symbol x is included to check all digit bounds. Three primitive
cases suffice; complementing all carry bits, p to 2m-p, rho to 2m-rho,
x to 4m-x, and y to 4m-y supplies the other three cases.

* For 0 -> 0 at y=0, a source (e,f,p)=(0,0,0) gives targets
  (S(a,d),0,F,F), F=0,1, with x=b*d-a, except when (a,d)=(1,0).
  A source (1,1,0) gives (S(a,d),1,1,0), with x=m-a+b*d.
  When a!=d it also gives ((a,d),1,1,0), with x=2m.
  No other source second-carry fiber works.
* For -1 -> 2m at y=2m-1, the source is necessarily (0,1,0).
  Its targets are (S(a,d),1,F,2m-1+F), F=0,1, with
  x=2m-a+b*d, except when (a,d)=(0,1).
* For 0 -> -1 at y=b, the source must be (0,1,1). Its target is
  (S(a,d),0,1,0), with x=m-a+b*d. When a!=d it also gives
  ((a,d),0,1,0), with x=2m.

Here a displayed triple for the source means (e,f,p), not first carries.
These lists follow by solving u+v and u-v in the raw equations. For
example the first -1 -> 2m case has u+v=4m, hence u=v=2m;
the first-pair swap and its sole excluded pair then follow immediately.
For the midpoint cases u+v=2m, the ordinary solution is u=v=m.
The only alternatives are (u,v)=(0,2m) or (2m,0), which give the
additional unchanged first pair when a!=d. Thus the lists are exact,
including first-carry alternatives and both legal next high carries.

Solving (1) within the four ordinary coordinate classes, requiring both
reference endpoints to be strictly interior, now gives:

| Phase t | C | Reference class and r | w_t modulo N |
| --- | --- | --- | --- |
| even | m-1 | B, r=m+1 | 5/4 |
| even | b | C, r=m-1 | -5/4 |
| odd | 0 | C, r=m-1; A, r=m-1 | -5/4; -7/4 |
| odd | 3m | B, r=m+1; D, r=m+1 | 5/4; 7/4 |

All omitted phase/output combinations are impossible. The fractions are
modular inverses. For example class B at r=m+1 has w=3m+8 and
4w=3N+5; class A at r=m-1 has w=3m+5 and 4w=3N-7.
The other two values follow by complementation.

In the qualifying critical half-arc, coordinates are distinct and the
two antipodal members of any signed pair are P=L/2 columns apart.
Hence {5/4,-5/4} contributes at most one candidate column, and
{7/4,-7/4} at most one. This proves the asserted bound of two columns
for any consecutive boundary contacts on that half-arc. It is a bound
on possible columns across all outer histories, not only on one path.

## 3. A centered modular recurrence

Define the residue q_t=4rho_t+9 modulo N. Since 4m=-9 modulo N,
(1) gives

    4y=-4w+kappa-9beta modulo N,
    kappa=-2c+13d-4D-17               (t even),
    kappa=2c-15d-7                    (t odd).

Multiplying (2) by four uses 4(b+1)=-10 modulo N. Adding nine
to the target and subtracting the centered source yields the exact law

    q_(t+1)=-q_t-4w_t+delta_t-10z_t modulo N,       (4)
    delta_t=1-2c+13d-4D-9beta          (t even),
    delta_t=11+2c-15d-9beta            (t odd).

Every carry and beta is Boolean, so

    |delta_t|<=14  (even),  |delta_t|<=13  (odd).   (5)

These inequalities hold without retaining only realizable carry
combinations. Thus they are safe relaxations of every raw history.
At the four boundaries the centered residue has the small representative

    rho:   -1    0    2m    b
    q:      5    9    -9   -5.                    (6)

This centering is useful: the dependence on the base has disappeared
from the endpoints and from the error term in (4).

## 4. The short-gap congruence

Consider consecutive exceptional visits at phases a and a+k. Intermediate
ordinary boundaries are allowed, but there is no intermediate
exceptional value. Consequently z_a,...,z_(a+k-2) are zero, and the
last switch satisfies q_(a+k)=-5z_(a+k-1) using (6). Iterate (4),
write w_(a+j)=(-2)^j w_a, and put

    H=sum_(j=0)^(k-1) (-1)^(k-1-j)delta_(a+j).

The geometric sum is exact and gives

    q_(a+k)=(-1)^k q_a
             +4*(-1)^k*(2^k-1)w_a+H-10z_(a+k-1).

Replace the last switch using q_(a+k)=-5z_(a+k-1), and multiply
by (-1)^k. The result is

    4(2^k-1)w_a=A modulo N,
    A=-(-1)^k q_(a+k)-q_a-(-1)^k H,
    |A|<=14k+10.                                  (7)

Both endpoint representatives have magnitude five. Equation (5)
bounds H by 14k. This proves (7) through arbitrary ordinary boundary
history; it is not an inference from scalar continuation.

The slightly sharper replacement 14k -> 14ceil(k/2)+13floor(k/2)
is available for either starting parity. We retain 14k to keep the
counting statement simple. Consecutive exceptional visits cannot have
k=1, by the omitted-output argument in Section 2.

## 5. Global counting theorem

Let a raw path run over n columns of an interior reference segment
whose coordinates do not repeat. Suppose the initial row is ordinary,
and let E be its number of exceptional target visits. For any integer
K>=1 define

    M_K(N)=sum_(k=2)^K (28k+21)*gcd(2^k-1,N).       (8)

Then

    E <= 1 + M_K(N) + floor(n/(K+1)).              (9)

The bound is harmless if E=0. Otherwise consecutive exceptional visits
give E-1 gaps. There are at most floor(n/(K+1)) gaps longer than K.
For a fixed k<=K, (7) has at most 28k+21 integer right-hand sides.
For each one, a linear congruence modulo odd N has either zero or
gcd(2^k-1,N) solutions. Therefore at most the corresponding summand
in (8) distinct coordinates can start a gap of that length. The
reference never repeats, so these bounds also count possible starting
phases. Summing over k proves (9). Overlaps between solution sets only
make (8) an overestimate.

For the actual critical-seed path up to phase t<=J, take n=t-2.
The entire half-arc is nonrepeating. Combining (3) and (9) gives the
new pathwise correction bound

    |Z_t| <= min(floor((t-2)/3),
                 1+M_K(N)+floor((t-2)/(K+1)))       (10)

for every chosen K. The minimizing K may be used without any assumption
about which exceptional histories exist.

This is uniformly sublinear in elapsed length. Indeed

    M_K(N) <= (28K+21)*sum_(k=2)^K (2^k-1)
            <= (28K+21)*2^(K+1).

Taking K=floor(log_2(n)/2) for n>=16 gives

    E <= 1+(28K+21)*2^(K+1)+floor(n/(K+1))=o(n).   (11)

In particular the generic asymptotic bound is O(n/log n), with an
additional O(sqrt(n)*log n) term displayed in (11). The constants are
uniform in the base, for all such nonrepeating reference segments.
This conclusion uses the growing set of arithmetic restrictions (7);
a fixed finite-state carry graph alone cannot supply it.

## 6. A sharper exact count for N=6661^h

The [odd-root family certificate](odd-pulse-root-window.md) proves

    p=6661, ord_p(2)=2220,
    2^2220=1+1751p modulo p^2.

The order of 2 equals that of -2 here because 2220 is divisible by
four: if 2^r=1 with r odd, (-2)^r=-1 would force an order with
2-adic valuation one, contradicting ord_p(-2)=2220. If r is even,
the orders agree directly. The nonzero lifting coefficient and the
binomial expansion give, for every integer k>=1,

    gcd(2^k-1,p^h)=1                         if 2220 does not divide k,
    gcd(2^k-1,p^h)=p^min(h,1+v_p(k/2220))     otherwise.              (12)

This is a divisor identity, with no orbit computation at modulus p^h.
Put d_j=2220*p^(j-1) and u_j=floor(K/d_j). Expanding (12) as nested
divisibility indicators evaluates (8) exactly:

    M_K(p^h)=14K^2+35K-49
       +sum_(j=1)^h (p^j-p^(j-1))
                      *(14d_j*u_j*(u_j+1)+21u_j),  K>=1.          (13)

The term -49 removes k=1. Terms with d_j>K are zero. An economical
upper bound, useful for asymptotics, follows by summing just the gcds:

    sum_(k=1)^K gcd(2^k-1,p^h) <= K*(1+3ell),
    ell=0                                  if K<2220,
    ell=min(h,1+floor(log_p(K/2220)))         otherwise.            (14)

The factor three is exactly (p-1)/2220. Thus M_K is
O(K^2*(1+log K)), uniformly in h. Choosing K on the scale
(n/log(n+2))^(1/3) in (9) yields

    E=O(n^(2/3)*log(n+2)^(1/3)),                  (15)

again uniformly in the exponent h. Formula (13), rather than this
asymptotic notation, is the reusable exact bound for any given horizon.

## 7. What this changes, and what remains open

The earlier eight-state bound permits a linear correction magnitude.
Equations (10)-(11) prove that a path on a sufficiently long nonrepeating
reference arc cannot keep producing such a correction at constant
density. For the odd-root prime powers, (13) gives a stronger numerical
constraint than a generic reference-free potential at large exponents.

This does not bound the formal center s_t^0 by itself. It also does not
show that a locally legal odd-root window is reached from the pulse
seed. In particular a local path with correction zero is consistent with
every correction-count bound. A future argument must combine the exact
formal digit discrepancy with (10), or control occupancy and carry
history in another way. No all-odd-base extinction theorem is asserted.

The initial route considered was to infer universal lifting from long
spacing between boundary contacts. The complete consecutive-contact
classification supports only two candidate columns, and does not rule
out contacts separated by one interior state. The counterexample in
the [fiber-recovery note](odd-pulse-fiber-recovery.md) remains relevant.
Counting gaps between exceptional visits avoids that failed shortcut:
ordinary boundaries inside a gap are retained throughout the proof.

## 8. Reproducible local controls

Run the new validator without rerunning historical scouts:

```sh
python3 -B scripts/validate_odd_pulse_boundary_contact_constraints.py
```

It checks the exact raw boundary fibers against the frozen independent
sum/difference column solver; all ordinary reference coordinates in
selected small bases against the six coordinate cases; the centered
recurrence and short-gap certificate on locally generated raw histories;
and the prime-power summation formulas against direct gcd sums. These
are controls of the derivations, not the premise of the asymptotic
theorem. The report records the unchanged starting checkpoint and source
hashes. Only new files belong to this continuation.
