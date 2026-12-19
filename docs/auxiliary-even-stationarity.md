# Stationary auxiliary rays in every even base

## 1. The object being classified

At retained width m in base b, put s=c+R_m(c) and define

    Q(c,m)=(s+R_m(s)+1,m+1), provided s<b^m.

Leading zeros are retained. This differs from the compressed map P,
whose increment is in the first addition. The local radial carry
relation is the same for both maps, but Q has boundary roots

    (0,0,1,h,h), h in {0,1}.

A stationary radial ray is an infinite path from either root that
emits the consumed opposite-pair sum at every edge. It is a necessary
exterior structure. It does not assert the existence of a finite
center realizing an infinite trajectory.

## 2. An arithmetic decision for all even bases

Let b>=2 be even and N=2b+7. Follow the finite modular orbit

    x_0=10 mod N, x_(t+1)=2*x_t mod N.

Stop at the first signed residue in {+1,-1,+3,-3}, or when an earlier
residue repeats. The complete classification is:

* First hit +1 or -1: a stationary Q ray exists, with an eventual
  constant critical tail.
* First hit +3 or -3: no stationary Q ray exists.
* Repeat without either hit: a stationary root-return cycle exists.

The last case also yields the exact conditional center-padding identity
in Section 6. The first case is deliberately kept separate: an eventual
critical tail alone is not an arbitrary-center padding construction.

In particular every base b=4 modulo 10 is in the root-cycle case. The
criterion also handles all other even bases; no finite base cutoff is
part of the theorem.

## 3. Reduction to the already proved local carry classification

The [stationary arithmetic classification](stationary-arithmetic-classification.md)
proves the following local results for every even b=2m>=4. They depend
on the invariant c+e=1, which both Q roots also satisfy, and not on the
choice of P boundary roots. We reuse those all-parameter results.

For state (c,d,e,f,k), use coordinate

    w=k+(b+3)c+d-f-b-1 mod N.

The ordinary classes and their coordinate intervals are

    C: 1..m,          D: m+3..2m+2,
    A: 2m+5..3m+4,    B: 3m+7..4m+6.

There are two exceptional states G at w=m+2 and E at w=3m+5,
which are opposite modulo N. The missing residues are

    0, +/-(m+1), b+3, b+4.

Ordinary edges to represented live states follow F(w)=-2w modulo N.
The previous all-parameter digit inequalities prove that every such
edge really exists. E and G each shortcut two F steps:

    E -> b+4 -> -1,       G -> b+3 -> +1.

The actual carry transition skips the middle unrepresented residue.
At +1 or -1 an optional stationary self-loop exists, consuming b-1.
Apart from those two self-loops, there is no alternative infinite
continuation outside these ordinary and exceptional transitions.
The transient classes R,T have only dead successors.

The terminal-carry-zero Q root (0,0,1,0,0) is dead for every b>=4:
the live E class would require k=m-1, whereas this root has k=0.
At b=4 that required k is one; larger m only increases it.
The other Q root is A(k=1), with

    w_0=b+6.

It is live because 1<=m-1. Thus this single modular start determines
the answer for every even b>=4.

## 4. Why the first hit is decisive

Before meeting E or G, a possible infinite path follows F. The missing
zero residue is unreachable because F is a permutation and w_0!=0.
The residues b+3,b+4 have F predecessors G,E respectively, so neither
can be reached first. The remaining obstructions are +/-(m+1).

A path cannot evade an earlier obstruction using the self-loops at
w=+1 or -1. Their second F predecessors are G and E. If the first
visit to a self-loop coordinate occurs at time t>=2, an exceptional
state was already reached two steps earlier. Visits at t=0 or t=1
are impossible: w_0=b+6 differs from +1,-1 for N>=15, and
F(w_0)=-5 differs from them as well.

Therefore the first of an exceptional state or an obstruction decides
the outcome. At an exceptional state the explicit shortcut reaches a
self-loop, proving existence of an infinite stationary path. At an
obstruction all infinite continuations are blocked. If neither occurs,
the finite modular orbit returns to the root, with every edge legal.

Multiplication by four is invertible modulo odd N. It sends

    w_0 -> 10,
    +/-(m+2) -> +/-1,
    +/-(m+1) -> +/-3.

Under it, the dynamics is still multiplication by -2. Replacing -2
by +2 changes only the sign at alternating times, so it does not
change the first encounter with either signed target pair. This proves
the criterion in Section 2.

Base two is an explicit boundary case. Its carry-zero root has the
legal path

    (0,0,1,0,0) --0/0--> (0,1,1,0,1)
                               --1/1--> (0,1,1,0,1).

The modular criterion starts at 10=-1 modulo11 and reports the same
positive answer. It does not use the b>=4 interval proof at b=2.

## 5. An infinite sufficient progression and contrasting cases

If b=4 modulo10, then 5 divides N and gcd(10,N)=5. Every doubling
iterate still has greatest common divisor five with N, so it cannot
equal +1,-1,+3, or -3. The finite orbit therefore returns without
either hit. This proves the root-cycle family for every such b.

Some small decisions illustrate why the new roots matter:

| Base | Q outcome | Explanation |
| ---: | --- | --- |
| 2 | Critical-tail escape | The explicit 0,1,1,... path above |
| 4 | Root cycle | Radial sum 2 repeats; Q has exact one-pair padding |
| 6 | Critical-tail escape | 10*2=1 modulo19 |
| 8 | Obstruction | 10*2=-3 modulo23 |
| 12 | Root cycle | The orbit of ten avoids all four signed targets modulo31 |
| 18 | Obstruction | 10,20,40=-3 modulo43 |

Base18 has a stationary P buffer but no stationary Q ray. Base6 has
a stationary Q ray but no stationary P ray. The increment's position
therefore changes the classification; transferring the old criterion
without changing its root would be incorrect.

## 6. Exact padding from a root-return word

Let S=(s_0,...,s_(L-1)) be the radial word on a stationary cycle
returning to Q's carry-one root (0,0,1,1,1). Put K=b^L and

    U=sum s_i*b^i,       V=sum s_i*b^(L-1-i).

The returned first-addition carries give 0<=U,V<K. The returned
second-addition carries and pending high digit give constants D,J:

    U+R_L(V)+1=K+D,       0<=D<K,
    V+R_L(U)=b*J,         0<=J<K.

For the second equality, the innermost high second-addition incoming
carry is one and its pending output digit is one. Consequently the
unshifted sum V+R_L(U) is divisible by b. The other high output digits,
including the outer terminal carry, form J. The stationary emitted
pairs assert precisely

    digit_i(D)+digit_(L-1-i)(J)=s_i.

These are finite block identities, derived from the returning carries.
They also supply a direct independently checkable form of the argument.

Now take any literal center c at width r, with M=b^r and
s=c+R_r(c)<M. For any legal exterior digit split of S, the first
addition of the full word has disjoint normalized blocks U,s,V.
It fits width r+2L. The second addition and its increment give

    Q(S[c]) = D+b^L*(s+R_r(s)+1)+b^(r+L+1)*J.

The center term lies in [1,2M-1], hence fits width r+1 for every
b>=2, including the empty center. The opposite sums of D and J are
S. Thus

    Q(S[c])=S[Q(c)] whenever Q(c) is defined.

The equality is of exterior radial sums and the literal center.
Repeating this argument handles any number of enclosing S blocks and
any finite number of actually defined center maps. It provides the
same sufficient growth-cycle mechanism as the
[base-nineteen construction](nineteen-center-padding.md).
It does not assert equality of the inner and wrapped source domains,
and does not classify the inner-overflow branch in other bases.

For example in base4, S=(2), U=V=2, K=4, D=J=1. The displayed
identities give Q(2[c])=2[Q(c)] on the inner domain. Separately, the
[auxiliary image investigation](auxiliary-image-restrictions.md) proves
that base-four all-one words have an infinite Q orbit from a finite
seed. That elementary witness solves auxiliary persistence in base
four, while providing no ordinary Lychrel construction.

## 7. Evidence and remaining work

The implementation constructs every selected positive ray and checks
its individual carry edges. A complete finite census is a separate
control of the arithmetic classification, not the proof for all bases.
Important distinctions are retained: root cycles, eventual critical
tails, actual conditional padding, and infinite finite-seed survival
are different conclusions.

The ray classification and conditional padding theorem alone do not
prove infinite finite-seed survival. The separate base-four auxiliary
witness is distinguished from these results and from ordinary Lychrel
existence, which is not proved. The unchanged center-padding predecessor is pinned by
SHA-256 d16b0745cce38d2dfbd1b7d871aa47380bc08061bb2de1f874d6f41889623e62;
its 1127 non-overview bindings remain frozen.


## 8. Independent checks and reproduction

The finite census covers all 75 even bases from two through 150. It has
8,336 reachable states and 8,313 carry edges. The arithmetic criterion
agrees in every case, with 58 positive bases: 32 root cycles and 26
critical-tail escapes. The 32 root cycles have their exact polynomial
padding constants checked separately. Literal arithmetic verifies 8,164
padding cases at center widths zero through two with both endpoint
exterior digit splits; only centers in the stated inner domain are used.

The independent validator does not import the new producer's arithmetic.
For each source state it enumerates all sixteen inward carry quadruples,
eliminates the input sum from the stationary column equations, and
reconstructs every reachable edge. Sink deletion independently detects
cycles. Five affine coordinate identities are checked as coefficient
identities in the unrestricted integer parameter m, while the underlying
live-state and edge-existence lemmas are the frozen all-parameter proof.
The finite census is not used to infer the all-base classification.

```sh
python3 scripts/certify_auxiliary_even_stationarity.py
python3 scripts/validate_auxiliary_even_stationarity.py
python3 -m unittest discover -s tests -p test_auxiliary_even_stationarity.py -v
```

The [certificate](../results/auxiliary_even_stationarity_certificate.json.gz)
and [independent report](../results/auxiliary_even_stationarity_validation.json)
bind the current proof and sources. Rejection tests cover a missing carry
edge, an incorrect first-hit outcome, a corrupted padding constant, and
unsupported scope extensions. Eleven focused tests pass before the full
integration regression.
