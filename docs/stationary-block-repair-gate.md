# Exact finite-center gates for stationary prefix jumps

The earlier one-step predecessor language describes necessary carry
paths, and the first-defect theorem decides whether one existing
defect repairs. This note joins those results to give an exact test
for a whole block with its actual retained center. It permits arbitrary
multi-pair jumps; it does not assert a bound of one on prefix growth.

The test needs one actual first carry from the inner center. An actual
second carry is needed only when the final supplied column is critical
and unchanged. Internal critical columns impose the known neighbor
rules. No independent boundary carries are substituted for the center.

There is also a uniform, small actual-image example: in every
stationary-positive base `b=16t+3`, `t>=3`, explicit words of widths
`7 -> 8 -> 9` have exact stationary prefix lengths `1 -> 3` on the
last map. The independently recorded long trajectories from `K3` and
`K4` supply genuine short-kernel ancestors for two separate instances
of the same local mechanism.

## 1. Statement with the finite-center boundary

Let `b=2m+1` be any stationary-positive odd base, so `m>=2`. Let the
periodic stationary word be `S`, with raw reference states

    q_i=(a_i,d_i,1-a_i,1-d_i,p_i),
    r_i=p_i+d_i-a_i,
    a_(i+1)=d_i,  S_i=r_i+r_(i+1).

Indices may extend beyond one root period by repetition. The root has
`a_0=d_0=0`, `r_0=1`. A critical site has stationary second sum `b-1`;
its class is either `A` with `a_i=d_i=0`, or `D` with `a_i=d_i=1`.

Take an actual retained source of width `n`, and an integer `j>=1`
with `n>=2j`. Its first `j` genuine radial pairs have sums
`x_0,...,x_(j-1)`. Let `I` be the literal interior after removing these
`j` pairs. It may be empty. Let

    Phi(I)=(epsilon_0,eta_00,eta_01,epsilon_1,eta_10,eta_11)

be its exact two-addition carry summary, with the convention of
[the carry-summary theorem](center-carry-summary.md).

**Block gate theorem.** The source has a defined `Q` map whose first
`j` output pairs are `S_0,...,S_(j-1)` if and only if the following
conditions hold.

1. At every supplied position there is a bit `theta_i` such that

       x_i=S_i+(2d_i-1)m theta_i.                         (1)

   Set `f_i=1-d_i` when `theta_i=0`, and `f_i=d_i` when
   `theta_i=1`. Also set `f_(-1)=1`.

2. The actual inner first carry obeys

       epsilon_(a_j)(I)=d_j.                            (2)

3. Define the actual terminal second carry

       f_j=eta_(a_j,f_(j-1))(I).                        (3)

   At every critical site `i<j`, require

       critical A: f_i=1 implies f_(i-1)=f_(i+1)=1;
       critical D: f_i=0 implies f_(i-1)=f_(i+1)=0.     (4)

Only the test at `i=j-1` can use the boundary value (3). Moreover,
its implication is active precisely when that critical column is
unchanged, `theta_(j-1)=0`. Therefore the actual second-carry bit is
unnecessary in all other cases.

This is an exact test for an actual source and center, not just a
necessary prefix path. It includes an empty interior, using its
summary `001101`. It does not cover a newly created central pair as
if that pair already existed in the source; the guard `n>=2j` is
essential.

## 2. Proof

The local necessity argument in
[the stationary predecessor theorem](odd-stationary-preimages.md)
applies to each emitted stationary symbol. It needs the local
reference ranges and the root normalized value, not completion of a
whole root period. Induction therefore gives (1), reference first
carries at every cut, normalized pending value `r_i`, and second
low carry `f_(i-1)`. This already forces (2). At the final cut, the
second carry is the literal value (3), rather than an arbitrary final
carry allowed by the necessary prefix language. The same digit bounds
give (4), including its actual boundary condition. This proves
necessity for every positive prefix length, even beyond one period.

For completeness, the following direct column argument proves
sufficiency and explains why there are no further center conditions.
The stationary pair ranges are

    d_i=0: m<=S_i<=b-2;
    d_i=1: b<=S_i<=3m.

Both choices in (1) lie in `[0,2b-2]`. In the first case both are
strictly below `b-1`; in the second both are strictly above `b-1`.
Thus no candidate source pair is first-neutral. For either incoming
first carry its outgoing carry is `d_i`. Starting from the root and
using (2) at the inside boundary, every first-addition digit and carry
is therefore the intended one. The first outer carry is `d_0=0`, so
the ordinary `Q` map is defined.

Write `D=d_(i+1)`. Its first-sum digit pair is

    u_i=x_i+a_i-bd_i,  v_i=x_i+D-bd_i,
    U_i=u_i+v_i.

For an unchanged noncritical column, `U_i` is the stationary
nonneutral second sum. For a changed column it is

    U_i=U_i^*+(2d_i-1)(b-1).

The stationary ranges give the following exact alternatives:

* Every noncritical column has both outgoing second carries equal
  to `f_i`, independently of the incoming bits.
* A changed critical column is also nonneutral, with sum zero at
  critical `A` or `2b-2` at critical `D`; both carries equal `f_i`.
* An unchanged critical column has `U_i=b-1`. It transmits the
  incoming low and high second bits, so both equal the required
  `f_i` exactly when (4) holds.

Starting the low second pass with one, and the high pass with the
actual bit (3), proves all intended second carries. The pending high
digit at cut `i` is then

    P_i=r_i-f_(i-1)+f_i,

and the emitted low digit is

    l_i=r_(i+1)+f_(i-1)-f_i.

These are actual digits produced by the additions, hence legal. Their
sum is `r_i+r_(i+1)=S_i`. This verifies every required output pair and
completes the iff proof.

## 3. First-defect repair and multi-pair support

At a critical site the neighboring reference high first carries equal
the critical value. Hence (4) can also be expressed using defect bits:

    theta_i=0 at a critical site implies
    theta_(i-1)=theta_(i+1)=0,                           (5)

when both neighbors are supplied source pairs. Thus a changed pair
adjacent to a critical site forces that critical pair to change too.
At a final critical column, retain the actual carry condition (3)-(4)
instead of inventing an unsupplied right defect bit.

Suppose the source has exact stationary prefix `k`, followed by an
existing defect. To increase the output prefix through `j>k` genuine
source pairs, the first changed bit is `theta_k=1`; subsequent bits
may be zero or one. Later source pairs already equal to `S` can be
revealed in the same map after the earlier defect repairs. A jump of
two does not require two changed pairs.

For `j=k+1`, any critical site immediately before the defect violates
(5). The terminal column is changed, so no second carry condition is
needed. Condition (2) becomes exactly
`epsilon_(d_k)(I)=d_(k+1)`, and (1) requires the known repair value.
This recovers the earlier
[first-defect repair theorem](stationary-defect-repair-gate.md), with
the same actual interior after the defect.

For larger jumps the theorem provides the complete extension: inspect
the two-symbol word and critical neighbors, then close the last
boundary against its actual first carry and, in the one exceptional
case, its actual second carry.

## 4. Prefix ceilings and their boundary exception

For a finite source define its *modular prefix* `M` as the number of
initial genuine pairs with `x_i=S_i mod m`. Define its *two-symbol
prefix* `P` by the stronger condition

    x_i in {S_i, S_i+(2d_i-1)m}.

Both stop at the first failure, or at the end of the source pairs.
For either choice `R=M` or `R=P`, every defined map obeys

    E(Q(C)) <= R(C)+[n odd and R(C)=floor(n/2)],          (6)

where `E` is the exact matching prefix length. Indeed, every output
pair corresponding to a genuine source pair satisfies the necessity
part of (1). An odd-width source can additionally create just one new
central pair; an even-width source cannot. If the modular or
two-symbol condition already failed before the source center, that
extra pair cannot bypass the failure.

The two-symbol ceiling is at least as strong as the modular one:
congruence modulo `m` alone also permits other lifts outside (1).
Equation (6) is a useful exact screening rule. It is not a closed
temporal invariant for `M` or `P`, and there is no claim that either
quantity is bounded by `E+1` on short-kernel trajectories.

In fact, the independently reproduced witnesses in
[the short-kernel jump note](short-kernel-prefix-jumps.md) are

| Base and kernel | Source time | Exact prefix | Modular prefix | Next exact prefix |
| :--- | ---: | ---: | ---: | ---: |
| `147, K4(105)` | 286 | 1 | 3 | 3 |
| `515, K3(105)` | 263 | 1 | 3 | 3 |

Both have first source pairs

    [b-3, b+4+m, b-11]

and actual interior summary `100100` after the third pair. They
therefore use the same block mechanism below. Those computations
provide full short-kernel ancestry; the general block theorem itself
neither assumes nor proves such ancestry.

## 5. A uniform three-pair repair block

For every stationary-positive odd `b>=39`, the first three reference
symbols and four reference states are

    S[:3]=[b-3,b+4,b-11],
    q0=(0,0,1,1,1),
    q1=(0,1,1,0,b-5),
    q2=(1,0,0,1,9),
    q3=(0,1,1,0,b-20).

These follow by direct substitution into the stationary column
equations. The bound `b>=39` ensures that the final `B` state has
pending digit at least `m`. None of the first three columns is
critical; their second sums are `2b-5`, `8`, and `2b-20`.

Take source pairs

    [b-3,b+4+m,b-11]                                    (7)

and any actual retained tail with `epsilon_0=1`. Its defect bits are
`(0,1,0)`. At the final cut `a_3=0,d_3=1`, so (2) holds. There is
no critical or second-carry condition. The block gate proves that the
output begins with all three stationary symbols. The source exact
prefix is one, while the output exact prefix is at least three.
This is an all-tail statement under the indicated actual first carry.

The full summary `100100` in the two short-kernel witnesses is
stronger evidence than needed for this local mechanism. The theorem
uses only its first bit.

## 6. A small uniform actual-image realization

Let `b=16t+3`, integer `t>=3`. In least-significant-first order define

    W = [8t-1,16t+2,16t+2,2t+5,4t-8,4t+5,0],
    C = [16t,8t+9,8t-17,8t+22,8t-17,8t+9,16t-1,0],
    Z = [16t-1,8,16t-16,6,5,16t-17,8,16t-1,1].

All displayed digits are legal. Direct retained-width addition gives

    Q(W,7)=(C,8),  Q(C,8)=(Z,9).                        (8)

Thus `C` is an actual `Q` image, not a free-boundary carry witness.
Its first three pairs are (7), and its remaining width-two tail is

    [8t+22,8t-17], with radial sum b+2 and summary 100100.

If the base is stationary-positive, Section 5 gives `E(C)=1` and
`E(Z)>=3`. The fourth radial pair of `Z` is `16t-11=b-14`, while the
fourth stationary pair belongs to the high band `[b,3m]` because
`q3` is a `B` state. Therefore

    E(C)=1,  E(Z)=3                                    (9)

exactly. This family realizes a two-pair jump at the small retained
widths `8 -> 9`, uniformly throughout the stated parameter range.
It does not assert that `W` or `C` descends from `K3` or `K4`.

The checker proves (8) without a finite parameter cutoff. Each
addition column has affine total `L(t)` and proposed carry `k`.
For its digit `D(t)=L(t)-k(16t+3)`, it verifies

    D(t)>=0,  16t+2-D(t)>=0 for every real t>=3.

Each inequality is equivalent to a nonnegative slope and a
nonnegative value at `t=3`. Induction proves the exact carries and
digits at every integer `t>=3`. Independent integer checks include
`t=10^18`; stationary positivity is not assumed for that large
parameter, so only the literal addition identity is checked there.

## 7. Verification and remaining scope

Run from the repository root:

    python3 -B scripts/verify_stationary_block_repair_gate.py

The [checker](../scripts/verify_stationary_block_repair_gate.py)
records its results in
[the new report](../results/stationary_block_repair_gate.json).
It independently computes retained integer `Q` and summaries, checks
every genuine cut in complete small radial-profile sets, and varies
candidate defect words around critical neighborhoods with actual
finite tails. Empty interiors and unchanged final critical columns
are included. It also checks both ceilings (6) and the unbounded
affine realization (8). It never replays an older checkpoint producer.

The old necessary predecessor language is not claimed as new. The
refinement here is its exact finite-center closure, its whole-block
repair formulation, and the resulting explicit small actual-image
jump family. No critical-cut invariant, short-kernel horizon exclusion,
universal termination, or ordinary Lychrel construction is proved.
