# Arithmetic classification of stationary radial carry rays

The radial checkpoint and its 1068 non-overview bindings are unchanged.
The object is the exact necessary five-coordinate fixed-ray transducer
of [stationary plateau buffers](stationary-plateau-buffers.md). A stationary ray means a path from
one of its two boundary roots, with output pair sum equal to input sum
on every edge. This is not a general plateau-termination statement.

## Result and scope

1. No odd base b>=3 has a stationary radial carry ray.
2. For even b>=2, a stationary radial carry ray exists if and only if
   3 is not congruent to a signed power of two modulo 2b+7:

       3 not in {+2^j,-2^j modulo 2b+7 : j>=0}.              (T)

3. In every even base satisfying criterion (T), an explicit periodic root-return word
   gives a robust buffer: every finite word with K matching outer pair
   sums completes at least K plateau maps, with arbitrary legal digit
   splits and arbitrary finite center, for all K>=1.

This is a complete classification of this stationary necessary
transducer, and a sufficient finite-buffer construction in all its
positive bases. It is not a classification of temporal or moving rays,
all long plateaus, or ordinary Lychrel numbers. In particular odd bases
may support temporal buffers, despite assertion 1.
Throughout this document, a "positive base" means an even base satisfying (T).

## 1. A universal carry invariant

Write a stationary edge as

    (c,d,e,f,k) --s/s--> (c',d',e',f',k').

The column equations are

    u=s+c-b*c', v=s+d'-b*d, t=u+v,
    a=t+e-b*e', k'=t+f'-b*f, a+k=s,

with all four carries bits and all digits u,v,a,k,k' in [0,b-1]. Both
roots have c+e=1. If c+e=1 at the source, stationarity gives

    v+k+1 = b*(c'+e').

The left side lies in [1,2b-1], so c'+e'=1. Induction proves the invariant
at every reachable stationary state, without a base census. It also gives

    v=b-k-1,
    s=b*(1+d)-k-1-d'.                                  (1)

Let

    x=k+b*c+d-f,
    w=x-b-1+3*c = k+(b+3)*c+d-f-b-1,
    N=2b+7.

## 2. Complete list of states with an outgoing stationary edge

For b>=3, among states satisfying c+e=1, the live states are exactly:

| Class | State | Range of k |
| --- | --- | --- |
| A | (0,0,1,1,k) | 0<=k<=floor((b-1)/2) |
| B | (0,1,1,0,k) | floor(b/2)<=k<=b-1 |
| C | (1,0,0,1,k) | 0<=k<=floor((b-1)/2) |
| D | (1,1,0,0,k) | floor(b/2)<=k<=b-1 |
| E | (0,0,1,0,k) | k=floor((b-1)/2) |
| G | (1,1,0,1,k) | k=floor(b/2) |
| R | (1,0,0,0,k) | k=0 |
| T | (0,1,1,1,k) | k=b-1 |

Here "live" means at least one outgoing edge, not infinite continuation.
All successors of R and T are dead. R is the terminal-F-carry-zero root.
The other root is C with k=1 (live for b>=3).

A direct derivation solves the inward high carries and the low carry
condition. From (1),

    u=b-k-1+c-d'+b*(d-c').

Except at the critical input s=b-1, legality forces c'=d. When c'=d,

    t=2b-2k-2+c-d',
    a=b*(1+d)-2k-1-d',
    k'=2b-2k-2+c-d'+f'-b*f.                           (2)

For A,C the condition on a is 2k+d'<=b-1, yielding the stated upper
half-range. For B,D it is 2k+d'>=b, yielding the lower half-range. The
remaining high-digit bounds permit inward bits precisely over those
ranges. For E, the two digit bounds force 2k+d'=b-1 and f'=0. For G they
force 2k+d'=b and f'=1. The flag combinations R,T have no c'=d
edge, since the lower and upper digit inequalities contradict each other.

For completeness, explicit inward-bit choices show that every listed
ordinary state does have an edge. All choices set c'=d. Write m=floor(b/2).
For A use (d',f')=(0,0), except in odd bases at k=m, where (0,1) works.
For C use (1,0), except in odd bases at k=m, where (0,0) works.
For B use (0,0), except in odd bases at k=m, where (1,0) works.
For D use (1,0) throughout. Substitution into (2) verifies the four
digit bounds. These edges need not lead to another live state; existence
of an outgoing edge is exactly the live-table claim.

If c'!=d, u's legal endpoint forces one of exactly two cases:

* c'=1,d=0,c=1,k=0,d'=0;
* c'=0,d=1,c=0,k=b-1,d'=1.

Both have s=b-1. They produce the self-loop at C(k=0), the self-loop at
B(k=b-1), or an edge from R or T to a dead state. Thus the only infinite
alternatives to the noncritical modular evolution below are those two
self-loops. Their w coordinates are 1 and -1 modulo N.

## 3. Ordinary edges are multiplication by -2

In A,B,C,D, f=1-d. For every edge satisfying c'=d, eliminating the digits
with (1)-(2) gives

    w' = -2w modulo N.                                (3)

This calculation does not require the target to be ordinary: it applies
also to targets E,G or dead boundary guesses. An input equal to b-1 can
still have c'=d, particularly on odd-base paths; such an edge remains
covered by (3). Only c'!=d introduces the self-loop or transient cases
classified in Section 2. Among A,B,C,D,E,G the w
coordinates are distinct. R and T duplicate coordinates of ordinary
states but cannot participate in an infinite path because their next
states are dead. Hence an infinite path must follow the unique ordinary
modular successor, apart from the two possible self-loops and the
exceptional E,G transitions described next.

## 4. Odd bases: the root orbit must meet a trap

Let b=2m+1, m>=1, so N=4m+9. The coordinates of the ordinary classes are

    C: 1..m+1,          D: m+3..2m+3,
    A: 2m+6..3m+6,      B: 3m+8..4m+8.

The exceptional states have coordinates

    G: m+2,             E: 3m+7 = -(m+2) modulo N.

Every E or G successor is dead. Specifically E maps to
(0,0,1,0,b-1), and G maps to (1,1,0,1,0); neither meets its class's unique
live k value. The only residues not represented by these six classes
are 0,b+3,b+4. Zero is unreachable from w=2 under multiplication by -2.
The other two residues have predecessors E and G respectively, so they
cannot be encountered before a trap.

Let F(w)=-2w modulo N, a permutation because N is odd. The nonzero-F
root is w=2. Since 4(m+2)=N-1,

    F^3(m+2)=2,
    F^2(-(m+2))=1,
    F^2(m+2)=-1.                                     (4)

The root is different from both traps. Its F cycle has length r>=4:
orders one,two,three would force N to divide 3,3,9 respectively, whereas
N>=13. Thus the root's forward modular orbit reaches trap G at index
r-3 before returning to the root, unless it already reaches E earlier.
It cannot escape using a self-loop: reaching w=1 requires passing E two
steps earlier; reaching w=-1 requires passing G two steps earlier.
Neither target equals the root or its immediate successor (that would
force N to divide 1,3,5). Consequently every possible infinite path is
blocked. Together with the dead-next root R, this proves assertion 1.

## 5. Even bases: the permitted modular orbit and exact edge existence

Let b=2m, m>=2, so N=4m+7. The coordinates are

    C: 1..m,            G: m+2,
    D: m+3..2m+2,       A: 2m+5..3m+4,
    E: 3m+5,            B: 3m+7..4m+6.

The five missing residues are

    0, +(m+1), -(m+1), b+3, b+4.                     (5)

The exceptional transitions are legal explicitly:

    E=(0,0,1,0,m-1) --(m-1)/(m-1)--> B(k=b-1),
    G=(1,1,0,1,m)   --(3m-1)/(3m-1)--> C(k=0).

In modular coordinates they replace two F steps by one:

    E -> b+4 -> -1,
    G -> b+3 -> 1.                                    (6)

Thus b+3 and b+4 are skipped. Their only F predecessors are E,G, and
neither skipped residue is an obstruction +/-(m+1). Zero cannot occur
on the root orbit. Only the two signed residues in (5) can obstruct it.

There is no gap between the modular criterion and actual carry edges.
Take any ordinary source q, and suppose its modular successor w'=F(w)
is one of the six represented classes. Let z be its unique state. The
four interval images show c'=d:

    C -> residues 2m+7..4m+5 (all targets have c'=0),
    D -> residues 3..2m+1   (all targets have c'=1),
    A -> residues 2m+6..4m+4 (all targets have c'=0),
    B -> residues 2..2m     (all targets have c'=1).

Missing residues are omitted from these statements. Set s by (1).
Then v=b-k-1 is legal, and u=v+c-d' is legal except possibly at C(k=0)
or B(k=b-1). Their successors are B(k=b-2) and C(k=1), respectively,
which force the required d'=1 and d'=0. The ranges of k in the table
give 0<=a<b directly in (2). Hence s=a+k lies in [0,2b-2].

It remains to check the high F digit. The modular identity gives

    t+f'-b*f = k' modulo N.

Both u,v are legal, so 0<=t<=2b-2. Since 0<=k'<b, the difference between
the two sides lies in [-2b+1,2b-1], strictly between -N and N. It must
therefore be zero. All four column equations are satisfied exactly.
The two explicit exceptional edges complete the construction.

## 6. Necessity and the signed-power criterion

If the modular orbit of w=2 avoids +/-(m+1), equations (3),(6) give a
finite return to the root, and hence a stationary infinite path. The
shortcut vertices never equal the root. Conversely, suppose an obstruction
occurs. A path cannot evade it using the B self-loop at w=-1, which is
immediately before returning to root on the full F orbit. If C's self-loop
w=1 occurs on the orbit, write r for its length. Then -1 belongs to the
cyclic subgroup generated by -2, r is even, and

    F^(r/2)(w)=-w,   F^(r/2-1)(2)=1.

The two obstructions are opposite, so one lies in the first half of the
orbit. It cannot equal 1, and is therefore encountered strictly before
the C self-loop. Shortcut removal does not change encounter order.
Thus an obstruction prevents every possible infinite path.

Finally 4(m+1)=N-3, so

    2*(-2)^t = +/- (m+1) modulo N
        iff (-2)^(t+3) = +/-3 modulo N.

The signed powers of -2 are precisely the signed powers of 2. This proves
criterion (T). Base two is a direct boundary case: both root paths die,
and 3 is a signed power of two modulo 11, agreeing with the criterion.

## 7. Every even base satisfying (T) supplies a robust finite buffer

Take the root cycle constructed above, choosing its noncritical edges
rather than either optional self-loop. Its input sums never equal b-1.
To check the two delicate endpoints,
A(k=0) could have input b-1 only with d'=0. Its modular successor, when
present, is B(k=b-3), which has d'=1. Similarly D(k=b-1) could have
input b-1 only with d'=1, whereas its successor is C(k=2), with d'=0.
In base four these two proposed successors are missing obstruction
residues, so the endpoints cannot occur on a positive root cycle.
Every other endpoint follows immediately from (1) and the legal low
Z digit. These facts are also checked by the unbounded integer-cell
certificates below. Its first symbol is 2 for b=4 and b-3 for all
positive b>=8; base six is
negative by (T). Thus the outer sum is always at most b-2 and a map from
any finite realization exists independently of the graph path.

For ordinary states, using e=1-c and e'=1-c', the second pair sum is

    A: t=a+b-1, C: t=a+b, B: t=a-1, D: t=a.

Only E and G have the critical value t=b-1. For A, equality would require
k=m-1,d'=1; however this source maps to A(k=1), forcing d'=0. For D,
equality would require k=m,d'=0; its successor is D(k=b-2), forcing d'=1.
The B,C cases exclude equality directly from the legal digit bounds.

E is followed by B(k=b-1), whose input is b and whose second sum is zero.
At the innermost known pair its uncertain inward Z carry changes that
sum only to zero or one, both killing the F carry. G is followed by
C(k=0), whose input is b-2 and whose second sum is 2b-2. At the innermost
known pair the two possibilities are 2b-3 and 2b-2, both forcing the F
carry because b>=4. Thus neither critical column can propagate an
unknown center carry beyond the last discarded pair.

More explicitly, with K prescribed opposite sums, the noncritical input
sums determine the Z high carries through depth K-1 and the Z digit sums
through depth K-2. Noncritical second sums fix F high carries directly;
an E or G receives a forced carry from its following column even if that
column is innermost. All output pair sums through depth K-2 therefore
match the root pattern. An input width at least 2K becomes width at least
2K+1, so these K-1 pairs remain disjoint. This proves

    K matching pairs -> defined map -> K-1 matching pairs.

At K=1 existence alone is enough. Induction gives K actual maps with
arbitrary finite center and arbitrary legal splits. Increasing K changes
the finite seed. No claim of one finite seed surviving forever is made.

## 8. New infinite sufficient progressions

The old b=4 mod 6 family follows because 3 divides N, so no signed power
of two can equal 3 modulo N. Two different sufficient progressions are:

* b=12 mod 62: N is divisible by 31, and signed powers of two modulo 31 are
  +/-{1,2,4,8,16}, which omit 3.
* b=18 mod 86: N is divisible by 43; direct modular enumeration of its signed
  power subgroup omits 3.

The criterion is stronger than either progression and also explains
sporadic-looking positives such as 42,56,60,72,74. It is not a claim that
the positive bases form finitely many congruence classes.

## 9. Unbounded symbolic certificates and finite controls

The certificate enumerates all 128 cases formed by base parity and the
six source/inward bits (c,d,f,c',d',f'). It reconstructs all four digit
inequalities after using the proved invariant c+e=1. Forty-four cases
are feasible; the remaining 84 carry an exact contradiction witness.
For every feasible case, a nonnegative rational combination of the
constraints proves the live-table source interval. The exceptional
branches and all c'!=d cases are also checked. This is a verification for
unbounded integer parameters m,k, not a finite base census.

The positive even-base edge construction has 24 source/target interval
cases: twelve feasible and twelve infeasible. Their certificates prove
all digit bounds, exact stationary output, the target pending digit,
c'=d, and both noncritical input and noncritical second sums for ordinary
source states. E and G are separately checked as affine exceptional
edges over unbounded m.

Integer endpoints matter. For example an A-to-E case implies m=2k+1;
combined with m>=2 and integral k, this gives k>=1. Relaxing all
parameters to real numbers would lose that conclusion. The certificate
therefore includes 201 explicit integer rounding cuts. Each cut first
forms a nonnegative integer combination of previous inequalities. For
an inequality am+ck+d>=0, it then divides the variable coefficients by
g=gcd(|a|,|c|) and replaces the constant by floor(d/g). This is equivalent
on integer m,k. The independent validator checks every combination and
every rounding step before checking the rational witnesses. No finite
cutoff on either parameter appears in this proof.

The validator also checks the ordinary modular identities, odd trap
identities, even shortcuts, and complete interval partitions as affine
polynomial identities. The finite cyclic-group and self-loop-order
arguments are written in Sections 4 and 6; a bounded scan is not used
in place of those arguments.

Finite certificates additionally save every complete fixed-ray graph for
bases 2 through 96 and every positive root cycle and unrestricted-output
phase graph in that range. The independent checker reconstructs all
carry edges, reachability, and component certificates. Literal arithmetic
controls exercise both extreme digit splits, empty centers, both center
parities, leading zeros, and full guaranteed durations. Their parameter
range is explicit and they remain separate from the unbounded proof.

An earlier read-only diagnostic compared all even bases 4 through 1000
with their complete fixed graphs, and rebuilt complete one-pair-loss
phase graphs for every positive case. Every comparison passed. That
diagnostic had a finite base range and no graph-state cap; it is recorded
as discovery evidence rather than a premise of the theorem.

No proof of arbitrary odd-base plateau termination follows. Odd-base
time-periodic buffers are compatible with the stationary exclusion.
Likewise the arithmetic criterion does not classify moving boundaries
or every route to unbounded finite duration.

## 10. Reproduction and preservation

```sh
python3 scripts/certify_stationary_arithmetic_classification.py
python3 scripts/validate_stationary_arithmetic_classification.py
python3 -m unittest discover -s tests -p test_stationary_arithmetic_classification.py -v
```

Artifacts: [certificate](../results/stationary_arithmetic_classification_certificate.json.gz),
[independent validation](../results/stationary_arithmetic_classification_validation.json),
[implementation](../lychrelf/stationary_arithmetic_classification.py), and
[predecessor checkpoint](../results/radial_checkpoint_verification.json).
The predecessor SHA-256 is
`1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c`.
All 1068 non-overview bindings remain unchanged.
