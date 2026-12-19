# A finite-cover attempt for short odd-root orbits

## Outcome and scope

The [four-interval extinction region](odd-pulse-robust-interval-union.md)
suggests replacing a character estimate with a finite avoidance argument.
For the actual odd-root problem the relevant coset is `-3K`, where
`K=<4> modulo N`, `-1 in K`, and `3K=5K`.

This note does not prove that every qualifying coset meets the fatal
region. It records two exact obstructions to weaker cover arguments:

* On the limiting circle, a four-point orbit has all the stated coset
  invariances and misses the region. It fails the required orbit parity
  and the modulus congruence, so it is not an actual counterexample.
* There are arbitrarily large moduli in the correct congruence class
  for which both small-numerator orbits, 3 and 5, avoid the finite
  region for arbitrarily many initial iterates. A quadratic character
  proves that these moduli fail the actual odd-root relation.

Thus using only a fixed local cover, or only simultaneous avoidance
of the two small-numerator prefixes, leaves a genuine gap. The missing
work is to exploit their membership in the **same** orbit, with the
required period parity. No qualifying extinction counterexample or
ordinary Lychrel result is asserted.

This is a new supplementary package. Existing proof files and the
frozen checkpoint `results/character_pulse_checkpoint_verification.json`
with SHA-256
`967fba9402a0fd7a2e5f1845a8cd446596677dd1ca221d0acce9765ab70f94a7`
are not modified. No archived suite or broad base scan is rerun.

## 1. Write the finite region inside its limiting region

Take `N=4m+9`, `m=3 modulo four`, and the memory budget `S=m/16`.
The robust interval note uses

    l=ceil((113m-96)/256),
    u=floor((175m-128)/256),
    I_C=[l+2,u+2],
    I_A=[l+2m+6,u+2m+6],
    F_N=I_C union I_A union (-I_C) union (-I_A) modulo N.

Substitution of `m=(N-9)/4` gives the following exact four intervals,
listed in increasing order. Endpoints are inclusive integer endpoints:

| Component | Lower endpoint | Upper endpoint |
| --- | --- | --- |
| C | ceil((113N+647)/1024) | floor((175N-39)/1024) |
| -A | ceil((337N+551)/1024) | floor((399N-135)/1024) |
| A | ceil((625N+135)/1024) | floor((687N-551)/1024) |
| -C | ceil((849N+39)/1024) | floor((911N-647)/1024) |

For example `113m-96=(113N-1401)/4`, and adding two to the
first lower endpoint adds `2048/1024`, producing `113N+647`.
For the A interval the additional shift is
`2m+6=(N+3)/2`, which produces `625N+135` and `687N-551`.
The other two intervals follow by subtracting the opposite endpoints
from N; `N-floor(x)=ceil(N-x)` and `N-ceil(x)=floor(N-x)`.

Every lower correction is positive and every upper correction negative.
Consequently the normalized finite region is contained in the closed
limiting region

    F_infinity = [113,175]/1024 union [337,399]/1024
                 union [625,687]/1024 union [849,911]/1024. (1)

In particular, avoiding (1) is sufficient for avoiding `F_N`. This
containment is exact; there is no approximation error to absorb later.

## 2. A limiting invariant coset that avoids all four intervals

Modulo 17 one has

    K_17=<4>={1,4,13,16},
    -1=16 in K_17,
    3/5=4 in K_17,
    X=-3K_17=3K_17=5K_17={3,5,12,14}.               (2)

Thus the normalized four-point set X/17 is invariant under
multiplication by four modulo one and under complementation. It has
the actual coset equality between the 3 and 5 translates, not just
two unrelated cycles. Its points all miss (1):

    175/1024 < 3/17 < 5/17 < 337/1024,
    687/1024 < 12/17 < 14/17 < 849/1024.             (3)

The first chain's middle inequality is immediate; its two outer
inequalities have positive numerator differences 97 and 609 over
17408. The second chain follows by complementation. The smallest
distance from X/17 to the closed set (1) is

    delta=3/17-175/1024
         =849/1024-14/17
         =97/17408.                                (4)

A finite cover of every abstract invariant coset based only on (2)
therefore cannot hold for this limiting region. The counterexample
does not satisfy the full target hypotheses: `|K_17|=4`, whereas the
target has `P=2 modulo four`, and `17=1 modulo 16`, whereas the target
has `N=5 modulo 16`. Also its formal m would be 2, outside the local
theorem's size range. Thus (2) is not a counterexample about the finite
fatal region for sufficiently large qualifying N. It identifies
exactly why those additional hypotheses cannot be omitted from a
proposed limiting-cover argument.

## 3. Arbitrarily long simultaneous avoidance from small numerators

The obstruction in Section 2 can also be approached from the actual
small numerators without violating the modulus congruence. For q>=2
define

    N_q=17*4^q+5,
    m_q=(N_q-9)/4=17*4^(q-1)-1.                    (5)

Then `N_q=5 modulo 16`, `m_q=3 modulo four`, `gcd(N_q,15)=1`,
and `m_q>=67`. In particular the size condition for the robust region
with S=m/16 holds: `m>=9m/16+24` follows from m>=55.

For both a=3 and a=5, the residues

    a*4^j modulo N_q,      0<=j<=2q-2,              (6)

avoid `F_(N_q)`. Here is a uniform proof of the entire stated range.

For `0<=j<=q-1`, no reduction modulo N_q occurs, and

    0<a*4^j/N_q<5/68<113/1024.                     (7)

Thus all these points lie strictly below the first component of (1).

For the remaining indices put j=q+r, where `0<=r<=q-2`. The exact
identity

    a*4^(q+r)/N_q
      =a*4^r/17 - 5a*4^r/(17N_q)                 (8)

follows by substituting `17*4^q=N_q-5`. The fractional part of the
first term belongs to X/17 by (2). The positive error in (8) obeys

    0<5a*4^r/(17N_q)
      <25*4^(r-q)/289
      <=25/4624
      <97/17408=delta.                            (9)

The last comparison is the integer inequality
`435200<448528`. The error is also less than the smallest point
3/17 of X/17, so subtracting it does not cross zero. Taking fractional
parts in (8) simply subtracts this error from the appropriate point
of X/17. By (4), the result still avoids (1). Section 1 now proves
avoidance of the finite `F_(N_q)`, completing the proof of (6).

Because F is antipodally symmetric, the negative reference numerators
`-3*4^j` avoid it over the same range. The length `2q-1` tends to
infinity. Hence a bound on the avoidance length cannot follow merely
from the correct modulus congruence and simultaneous short-prefix
information for the numerators 3 and 5.

## 4. Why the family is provably outside the odd-root class

The exact family (5) has

    N_q=1 modulo 12,
    N_q=2 or 3 modulo five.                        (10)

The standard quadratic-reciprocity formulae for Jacobi symbols give

    (3/N_q)=1,
    (5/N_q)=(N_q/5)=-1.                            (11)

These formulae hold for every positive odd modulus coprime to 15;
primality of N_q is not required. The first uses `N_q=1 modulo 12`.
For the second, five is 1 modulo four, and 2 and 3 are its two
quadratic nonresidues. Multiplicativity and invertibility of 5 imply

    ((3/5)/N_q)=(3/N_q)*(5/N_q)=-1.                (12)

Every element of `<4> modulo N_q` is a unit square and has Jacobi
symbol +1. Thus

    3/5 not in <4> modulo N_q.                     (13)

This excludes the family from the actual odd-root class uniformly,
without factoring any N_q or computing a discrete logarithm. In
particular, the two long avoiding prefixes in Section 3 are not
being asserted to lie on the same K orbit. Equations (11)-(13)
prove that they do not.

The argument has two complementary limitations: the small limiting
coset in Section 2 satisfies the root ratio but has the wrong parity;
the unbounded family in Section 3 has the correct modulus congruence
and long avoidance but fails the root ratio. Neither combines all
the actual hypotheses, so neither resolves the intended theorem.

## 5. Exact controls and remaining dependency

Run

    python3 -B scripts/odd-pulse-short-orbit-cover-controls.py

The companion checks the four endpoint conversions, the modulus-17
coset and rational margin, and the explicit initial ranges for the
five selected exponents q=2,3,5,10,20. It also evaluates the Jacobi
symbols with an elementary integer algorithm. These are controls for
the written unbounded argument, not a scan for qualifying bases or
a finite-base raw pulse replay.

A successful cover proof must use the actual relation
`3*4^j=5 modulo N`, the odd antipodal exponent `4^(P/2)=-1`, and
enough global orbit information to rule out such avoidance. No finite
cover or period-independent encounter bound with all these premises
has been established here. Integration of the proved current results
need not wait for that open-ended step.
