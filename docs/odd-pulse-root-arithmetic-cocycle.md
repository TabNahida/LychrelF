# A base-four digit cocycle for the root-arithmetic pulse problem

## Scope

The exact scalar existence projection stops at the first outer boundary.
A necessary integer-memory identity survives longer: it remains valid
through ordinary outer boundaries 0 and `2m`, until the first exceptional
value -1 or `b=2m+1`. This note proves that extension, expresses its even-phase
memory as a base-four digit cocycle, and translates the actual root-membership
condition into a constraint on that same multiplicative orbit.

None of these identities proves uniform endpoint exclusion, extinction,
or an inevitable visit to the known extinction interval. In particular,
necessary integer-memory states must not be treated as sufficient raw carry
paths after an ordinary boundary.

## 1. The integer lift through ordinary boundaries

Use relative phase t after critical A. The reference first carries are
`(c_t,d_t)`, its normalized value is `r_t`, and the retained inner row gives
outputs `C_t+f_t*m`, where `f_t` is an output-choice bit. On the reference
interior interval, the frozen pulse reduction gives

    C_t = 3m+1-m*d_t-r_t-c_t-d_(t+1),       t even,
    C_t = m-1-r_t+(3m+2)*d_t,              t odd.

Write `S_t=r_t+r_(t+1)`. The stationary reference recurrence yields

    C_t-S_t = m*(1-3d_t)+(1-2d_t),        t even,
    C_t-S_t = m*(d_t-1)+(c_t+d_(t+1)-1), t odd.       (1)

Set `s_2=1`. For every path with no exceptional outer target yet, there
is an odd integer sigma_t such that

    2rho_t = 2r_t+s_t+sigma_t*m.                       (2)

Initially sigma_2=-3. Define

    epsilon_t = 1-2d_t,                t even,
    epsilon_t = c_t+d_(t+1)-1,         t odd.

Then a valid simultaneous update is

    s_(t+1) = -s_t+2epsilon_t,
    sigma_(t+1) = 2*(1-3d_t+f_t)-sigma_t,  t even,
    sigma_(t+1) = 2*(d_t-1+f_t)-sigma_t,   t odd.     (3)

To prove this, the raw normalized law is
`rho_t+rho_(t+1)=C_t+f_t*m+(b+1)z_t`, where `z_t=E_t-f_outer,t`.
Digit legality forces `z_t=0` whenever the target is not -1 or b.
It remains zero when the target is 0 or `2m`; those two ordinary
boundaries therefore cause no failure of (1)-(3). Substituting (1)
proves (3), and its sigma update preserves oddness. No assumption that
the outer e and f bits remain free is used.

Since `|epsilon_t|<=1`, the necessary memory satisfies

    |s_t| <= 2t-3.                                    (4)

The bound holds through ordinary boundary contacts. It does not restore
an exact scalar existence quotient there: raw carry restrictions may
still remove candidate integer paths.

## 2. The digit cocycle

At even phases put `u_t=s_t-2d_t`. The stationary first carries satisfy
`c_(t+1)=d_t`. Applying (3) twice gives

    u_(t+2)-u_t = 4*(2d_t-1).                         (5)

The modular coordinate has `w_(t+2)=4w_t mod N`, with `N=4m+9`.
On every ordinary reference state one has exactly

    d_t = floor(4w_t/N) mod 2.                        (6)

This follows from the four disjoint coordinate intervals in the frozen
stationary classification. C lies below `N/4`, D between `N/4` and `N/2`,
A between `N/2` and `3N/4`, and B above `3N/4`. Their high first-carry bits
are respectively 0,1,0,1. The gaps do not create an ambiguity because the
claim is restricted to ordinary states.

If `a_j=floor(4w_(2j)/N)`, then

    w_(2j+2) = 4w_(2j)-N*a_j,
    u_(2j+2)-u_(2j) = 4*(2*(a_j mod 2)-1).           (7)

Thus the lift is the signed parity-digit sum of the base-four expansion
of the reference coordinate divided by N. Its initial value is `u_2=-1`.
This isolates a deterministic reference cocycle; there are no hidden
outer first-carry choices in (7).

## 3. Antipodal symmetry does not give monotone progress

For a qualifying two-critical orbit, let `L=ord_N(-2)` and `P=L/2`.
The frozen half-period theorem gives `L=4 mod 8`, so P is even and P/2
is odd. Put `K=<4> mod N`. Its order is P and

    4^(P/2)=-1 mod N.

The base-four digit word on a K orbit therefore has the exact symmetry

    a_(j+P/2) = 3-a_j.                                (8)

Indeed the antipodal coordinate is `N-w`, and, since `4w/N` is not an
integer, `floor(4(N-w)/N)=3-floor(4w/N)`. Its digit parity flips.
Consequently the full-period signed digit sum is zero, whereas the
half-period signed sum is odd.

The formal cocycle obtained by extending (7) around the entire reference
cycle thus has zero total drift and half-period change equal to four
modulo eight. This is a statement about the reference digit word. It does
not claim that the inner-row deletion or a particular raw pulse tail
continues around that whole cycle. It also shows why a proof based solely
on monotone accumulation over a full period would be invalid.

## 4. Actual root membership becomes a small-numerator orbit condition

Let `H=<-2> mod N`. In the target class, `-1 in H`, `3/5 in H`, and
`5 not in H`; both 3 and 5 are units. Here `-1 in K`, and K has index
two in H. Therefore

    3/5 in H
      iff the K orbit of 3 contains either 5 or 10.  (9)

If `3/5 in K`, the first alternative holds. Otherwise `3/5 in (-2)K=2K`,
which gives the second. Conversely either alternative puts `3/5` in H.
The two alternatives are exclusive, because `2 not in K` while `2 in H`.

Moreover `3 not in H`: otherwise dividing by `3/5` would put 5 in H.
Thus this K orbit avoids H itself, including every signed power of two,
but it must contain one of the two small numerators in (9). This is a
precise additional constraint beyond antipodal symmetry and trap avoidance.
The [root-orbit obstruction](odd-pulse-root-orbit-obstruction.md) exhibits
a legal antipodal critical cycle that lacks (9) and still reaches an
exceptional outer endpoint.

No assertion that (9) forces an early visit to the extinction interval
has been proved. A potential next argument must connect this particular
small-numerator recurrence with the occupancy restrictions and cocycle (7),
rather than assume a generic distribution property for multiplication by 4.

## 5. A necessary first-exception landmark

Let j be the first exceptional target phase. Compute `s_j^0` from the
switch-free update (3), using the already determined reference. If the
actual target is b, put `alpha=-1`; if it is -1, put `alpha=b`.
The raw normalized law then gives, for some odd sigma,

    2alpha = 2r_j+s_j^0+sigma*m.                       (10)

The normalized stationary coordinate satisfies
`2w_j=2r_j+c_j+2d_j+3 mod N`. Multiplying (10) appropriately and using
`4m=-9 mod N` yields

    8w_j = 8alpha-4s_j^0+9sigma+4c_j+8d_j+12 mod N. (11)

This relation also applies to a first ordinary boundary with
`alpha=rho_j` equal to 0 or `2m`. Equation (11) is a necessary landmark
filter, not an existence statement. In the intended class the right side
must lie in the coset `3H=5H`, which is disjoint from H. In particular,
a proposed landmark that is itself a signed power of two is excluded.
For general accumulated s, however, (11) is not restricted to a fixed
finite list of landmarks. Treating its integer memory as bounded by a
constant would discard the unresolved part of the problem.

## Checks and remaining gap

The companion verifier compares (6) with every ordinary state in bounded
bases, checks the antipodal digit identity and zero sum on bounded modular
cycles, and independently replays a raw tail that crosses an ordinary
outer boundary. It also checks (10)-(11) on a first exceptional transition.
The unbounded identities are proved above; the finite checks are regression
controls only.

    python3 -B scripts/validate_odd_pulse_root_arithmetic_cocycle.py

The intended uniform theorem is still open. The exact quotient before a
first boundary, the necessary lift through ordinary boundaries, and the
formal whole-cycle cocycle have different scopes and are kept separate.
