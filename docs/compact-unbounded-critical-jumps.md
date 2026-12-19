# Compact actual-image jumps of unbounded size

For every integer r>=0 put

    nu=24r+9,  b=5*2^nu-5,  m=(b-1)/2,  p=nu+2.       (1)

There is an explicit retained word X of width 2nu+5 such that both
Q maps in X -> Y -> Z are defined and

    E(X)=0,  E(Y)=0,  E(Z)=nu+2.                       (2)

Here E counts initial genuine radial pairs agreeing with the stationary
root S. Thus Y is an actual Q image, and its next map gains exactly
nu+2 pairs, crossing the first critical cut. The jump sizes are unbounded
across bases, while X has only 2*log_2((b+5)/5)+5 retained digits.

The older [interval-center theorem](odd-interval-centers.md) already
realizes arbitrarily long intervals through an entire stationary period.
The new consequence here is a compact critical-prefix realization whose
width depends only on nu; it never enumerates the full root period.
It does not assert a fixed-base unbounded jump, short-kernel ancestry,
infinite survival, or an ordinary Lychrel number.

## 1. The reference prefix without a full root cycle

Section 6 of the interval-center theorem proves that b is stationary-
positive, with exactly one critical site, of class A, at index nu.
Briefly, N=2b+7=5*2^(nu+1)-3 is divisible by 7 and 17. The signed
powers of two modulo 17 exclude 5, proving positivity. A power of -2
is -1 modulo 7 only at odd exponents and modulo 17 only at even
exponents. Thus -1 is absent from the global subgroup, excluding D.

The root coordinate satisfies 2w_0=5 modulo N. Since nu is odd,
4*(-2)^nu*w_0=-5*2^(nu+1)=-3 modulo N, the critical-A coordinate.
The root is a unit. For 1<=t<=nu the nonzero integer (-2)^t-1
has absolute value below N, so the root period exceeds nu and A
cannot occur earlier.

Write stationary states as (c,d,1-c,1-d,k). Their prefix is

    i=0:       A, k=1;
    1<=i<nu:   B, k=b-5*2^(i-1),       if i is odd;
               C, k=5*2^(i-1)-1,       if i is even;
    i=nu:      A, k=m;
    i=nu+1:    A, k=0;
    i=nu+2:    B, k=b-3;
    i=nu+3:    C, k=5.                               (3)

These are the inherited backward-run formulas with odd part
(b+5)/2^nu=5, followed by ordinary successor formulas. All states
are legal. Set r_i=k_i+d_i-c_i and T_i=r_i+r_(i+1), 0<=i<p.
Then T_0=b-3, and the next stationary pair is

    S_p=(b-2)+4=b+2.                                  (4)

## 2. A single head defect and its actual predecessor

Take C=T except C_0=T_0-m=m-2. In the
[projection theorem](critical-prefix-two-predecessor-projection.md),
this is the earliest B/C entry, at zero, with no ending changes.
The preceding run has ell=nu-1. Its heights are h_0=0 and
h_i=(-1)^i for 1<=i<=p. Put R_i=r_i+m*h_i. All R_i lie in
[0,2m-1], and

    R_nu=0,  R_(nu+1)=m,  R_p=m-1.                    (5)

Use constant second carries one. Starting with (a,d,e,f,k)=(0,0,1,1,1),
construct the radial input pairs by

    D_i=(R_(i+1)-a_i) mod 2,
    x_i=(R_(i+1)-a_i-D_i)/2+b*d_i+m,
    (a_(i+1),d_(i+1))=(d_i,D_i).                      (6)

The uniform constructor proves legal pair sums and the raw path x -> C.
Its first pair is (3m-3)/2, different from b-3, so E(X)=0.

The final first-carry pair is 11. Indeed R_1 is even, R_i is odd
for 2<=i<nu, and the last three parities in (5) are even, odd, even.
After the first edge the pair is 00. Repeated odd R values cycle it
through 01,11,10,00. Since nu=1 modulo four, the pair at boundary
nu-1 is 10; the last three values send it to 01,11,11. The final
raw state is therefore

    (1,1,1,1,m-1).                                    (7)

Split every x_i into legal exterior digits, and append the single center
digit 2m. This defines X of width 2p+1. At (7), both center additions
give 4m+1=b+2m, with outgoing carry one and residual digit 2m.
The exact splice in the
[actual-attainment theorem](critical-prefix-actual-two-step-attainment.md)
gives

    Y has prefix C and center [2m,m-1].                (8)

Thus the first Q map is closed on an actual finite center. Since
C_0=m-2, E(Y)=0.

## 3. The second map and the exact jump

For C -> T, the first carries at the cut are (0,1) and the low
second carry is one. The center pair in (8) has sum 3m-1>=b,
so its outgoing first carry is one. Its first-sum digits are m-2,m-1;
their sum is b-4. The low and high second digits are b-3,b-4,
with outgoing second carry zero. The preceding high second digit is
b-3. Consequently

    Z has prefix T and center [b-3,b-4,b-3].           (9)

Both steps now belong to the same actual X -> Y -> Z trajectory.
Z's next genuine pair is 2b-6, which differs from S_p=b+2 since
b>=2555. Hence E(Z)=p exactly. The critical cut is at nu+1=p-1;
the head defect permits a jump across it without violating the inherited
barrier for a defect at the critical location itself.

The growth values 24r+11 are unbounded. The jump's source Y has width
2nu+6, and its actual predecessor X has width 2nu+5. There is no
claim that any X or Y descends from a width-three or width-four kernel.

## 4. Verification and limits

Run `python3 -B scripts/verify_compact_unbounded_critical_jumps.py`.
The [report](../results/compact_unbounded_critical_jumps.json) checks
the small modular facts, the raw columns of (3) and (6), and two complete
digit-based Q maps for selected nu. It stores O(nu) digits and never
computes the full stationary cycle. The unbounded claim follows from
(1)-(9) and the cited theorems, not extrapolation from the controls.

An independent implementation checks nu=9,33,57,105 using whole
integers and the explicit prefix, and audits the final carry parity and
center formulas. These checks are recorded separately from the author's
larger selected parameter set. No eventual fate of the finite witnesses
is claimed, and no new ordinary Lychrel construction follows.
