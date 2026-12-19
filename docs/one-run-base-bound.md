# A finite bound on the base at fixed period and width

The [cut graph](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths)
decides a fixed base and period at unrestricted boundary width.
There is a second way to make the problem finite. **At a fixed period
and a fixed common boundary width only finitely many bases can occur.**
This remains true when the middle digit's reduced denominator shares
all its prime factors with the determinant of a layer.

The later [billion-base calculation](lifted-one-overflow.md) also
classifies every base with minimum common width at most twelve at
period three.

## 1. Statement

Let a one-run identity have period p, total growth g and a path of w
radial layers from the canonical exterior to the stable middle. Here w
is the common width on **each** side at a stable cut, using the same
cut at all phases. It can exceed the shortest written flank at one
phase. Use the [extreme-digit obstruction](one-run-boundary-dynamics.md).
In particular b>=4, and 1<=g<p by the [endpoint bound](universal-exterior-growth.md).
Write the cyclic middle digits as d_i and reduce d_i/(b-1) to a fraction
with denominator m. This denominator is constant and odd, with

    m > 1,     m divides 2^p-1.

Indeed the fractions evolve by doubling modulo one. Put

    L = 2^(p-g),    D = L-1,    R = g L,
    M_0 = 1,        M_j = R M_(j-1) + (D+R) D^(j-1).

Then the following bound holds for every such identity, even without
requiring any palindrome mismatches.

    b <= m M_w + (m-1) D^w.                                  (1)

One can use m=2^p-1 on the right without specifying a middle digit.
Also M_w = R^w + (D+R)(R^w-D^w)/(R-D). In particular at fixed p,g
the required width grows at least logarithmically with b.
The [period-three computation](one-run-period-three.md) applies (1)
to give a sharp minimum common width over all integer bases.

## 2. Affine coefficients at a cut

Fix all carries along one accepting path. For each phase in a layer
write Q_i=q_i+1 where q_i is the input pair sum. At each overflowing
phase use V_i=z_i+1, the buffered high digit minus the high carry,
plus one. The outer V_i are one. Primes below indicate the next
inward cut, lower case carries the current cut and upper case carries
the inward cut. The column equations become

    Q_(i+1) = 2 Q_i - b(C_i+h_i) + (c_i+H_i-1)      ordinary,
    Q_(i+1) = Q_i + V_i - b C_i + (c_i+h_i-1)      overflow,
    V'_i    = Q_i - b h_i                          overflow.

Every parenthesis in the constant term has absolute value at most
one. Regard b as a formal variable for this fixed carry choice.
The formulas need only be feasible at the actual base.

Around the time cycle, starting at any i, the multiplier of Q_i
is L. Subtracting the initial Q_i therefore leaves D Q_i on one
side. The weights on the ordinary constants sum to D since the
remaining numbers of doublings are 0 through p-g-1. Each of the
g overflow terms has weight at most L. Thus the cycle determines
every Q_i uniquely as an affine function of b and the V's.

Inductively, after j layers every V_i has the form

    (A_i b + E_i)/D^j,      A_i,E_i integers,   |E_i| <= M_j.

This starts with V_i=1. In the next layer all contributions to the
constant numerator from the old V's have total absolute value at
most R M_j. The new signed constants contribute at most (D+R)D^j.
The subtraction of b h_i has no constant part. This proves the
recursion, including D=1.

## 3. Why a nonzero coefficient must remain

At the stable cut the required value of V_i at an overflow is

    V_i = d_(i+1)+1-e_i
        = (r_i b + m(1-e_i)-r_i)/m,     r_i/m=d_(i+1)/(b-1),

where e_i is the stable carry and 1<=r_i<m. Some slope A_i/D^w
must differ from r_i/m. A denominator argument alone is insufficient
when m divides D^w. The following argument also covers that case.

Work with the slopes of the affine expressions modulo one. They are
rational classes of odd denominator, on which doubling is bijective.
Denote the slopes of Q_i and V_i by s_i and v_i in this group, and
put f_i=d_i/(b-1) modulo one. Thus f_(i+1)=2f_i. The three equations
in Section 2 give

    s_(i+1) = 2 s_i       ordinary,
    s_(i+1) = s_i+v_i     overflow,
    v'_i    = s_i         overflow.

Suppose all inward overflow slopes v'_i equal f_(i+1).
This fixes s_i=2f_i at every overflow. Going backwards over each
intervening string of ordinary phases by the unique odd-denominator
halving gives s_i=2f_i everywhere, including the phase immediately
following each overflow. Consequently at every overflow,

    v_i = s_(i+1)-s_i = 2f_i = f_(i+1).

Hence agreement of all slopes modulo one propagates **outwards**.
At the exterior the V's have slope zero, while no f_i is zero.
This contradiction proves the required mismatch. The argument
also covers consecutive overflows and a single overflow.

For a mismatched i, equality at the actual base gives

    b (m A_i - r_i D^w) = D^w (m(1-e_i)-r_i) - m E_i.

The left coefficient is a nonzero integer and the parenthesis on the
right has magnitude at most m-1. Taking absolute values proves (1).

## 4. Scope

The proof supplies an effective finite search for every prescribed
p and w. One may take the maximum bound over the admissible g, then
enumerate possible bases, schedules and finite cuts. It also shows
that a fixed carry assignment and prescribed fractional middle have
at most one possible base. It does not put a uniform bound on w as
the base varies or exclude unbounded periods at a fixed base. All
statements concern a single growing constant-digit middle with fixed
ends at each temporal phase.
