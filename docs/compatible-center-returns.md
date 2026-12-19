# Both terminal carries in the base-26 center problem

## 1. The exact enlarged center law

The frozen [temporal-head investigation](compatible-temporal-heads.md)
selected one second-addition overflow at a nonstationary base-26 boundary.
That was a valid restricted search. The full finite-center boundary has
two choices, which must both be retained in a complete search along this
head. This note derives their union, a repeatable growth criterion, and
modular restrictions on arbitrary cycles of center returns. It does not
construct a persistent finite seed.

Retain exactly n digits, including zeros, and put M=26^n. For phase
p in {0,1}, define K_0=12, K_1=0 and

    h = c+R_n(c)+p,
    F_p(c,n) = (K_p M+h+R_n(h), n+1),     h<M.       (1)

The lower inequality h>=0 is automatic. There is no second-overflow
condition in (1). The upper bound h<M remains essential, since R_n(h)
must reverse exactly n digits. Every output fits n+1 retained digits.

For a general carry boundary q=(a,d,e,f,k), the frozen formula was

    h=c+R_n(c)+a-dM,
    G_q(c,n)=((k-f)M+h+R_n(h)+e,n+1),

with both 0<=h<M and fM<=h+R_n(h)+e<(f+1)M required. Here the two
terminal possibilities in phase p are

    q_(0,f)=(0,0,0,f,12+f),
    q_(1,f)=(1,0,0,f,f),               f=0,1.       (2)

They have identical a,d,e,k-f. Since 0<=h+R_n(h)<2M, their disjoint
second-overflow domains cover every h allowed by the first domain.
Taking their union gives (1) exactly. This is an enlargement of the
old restricted maps G_(0,1), G_(1,1), not a change to their proof.
For example, F_0(0,0)=(12,1) is defined, whereas G_(0,1)(0,0) is not.

## 2. Exact transport through the head and the spatial block

Use the radial words

    H0=(7,6),                  H1=(15,26),
    S0=(16,40,31,31,35,16,26,34,26,19,6),
    S1=(20,12,16,24,31,28,10,19,19,15,26).

A radial word records opposite digit sums and the central digit if its
width is odd. W C denotes prefixing these pairs to any finite center C.
All statements are independent of the legal digit split realizing W.

The exact local addition relation, for q=(a,d,e,f,k), input pair x,
output pair y, and inward bits A,D,E,F, is

    u=x+a-26A,       v=x+D-26d,
    low=u+v+e-26E,   high=u+v+F-26f,
    y=low+k,         q'=(A,D,E,F,high),             (3)

with all four digits in 0..25. Enumerating every legal path in (3)
gives the following complete fixed-word relations:

* Q's two exterior roots, on input Hp and output H(1-p), give exactly
  two paths. Both start at (0,0,1,p,p); their final states are (2).
* On input Sp and output S(1-p), the root q_(p,0) has no path. The root
  q_(p,1) has exactly two paths, again ending at the two states (2).

The certificate retains every intermediate carry state in these paths;
the independent checker enumerates (3) directly. The two end states
correspond precisely to the two cases of the actual center's second
overflow. Consequently, whenever Fp(C) is defined,

    radial(Q(Hp C))  = H(1-p) radial(Fp(C)),
    radial(Fp(Sp C)) = S(1-p) radial(Fp(C)).        (4)

All maps in (4) exist. A legal path plus the actual center carries
supplies a complete addition at every digit; uniqueness of ordinary
addition proves the identities. The paths at the outer spatial block
use f=1, while the inner cut may use either f. Requiring f=1 at every
inner time step would discard valid finite centers.

Induction on k gives the same law for Sp^k C. It is a conditional law
on the stated inner domains. It is not a claim that every outer source
has an inner orbit, or that the displayed heads capture every Q orbit.

## 3. Finite center-return cycles would suffice

Let F alternate F0,F1, starting at phase p. A k-block edge C -> D means
that 22k maps exist and

    radial(F^(22k)(C)) = Sp^k radial(D).           (5)

C and D have the same retained width. The factor 22 is twice the
eleven-pair spatial block; an even number of maps restores the phase.
The residual center D need not equal C, and different edges may have
different positive block counts.

A finite directed cycle of edges (5) yields an infinite F orbit from
one finite center. After each edge, (4) transports every accumulated
outer block while the next edge supplies all inner domains. Each circuit
adds the total number of blocks. Radial equality suffices: c+R_n(c),
and hence the next literal output of Fp, depend only on the radial word.
The first identity in (4) then embeds this into an infinite finite-seed
Q orbit. The frozen base-26 [Q-to-P head](auxiliary-head-embeddings.md)
can subsequently transport that orbit. No such finite cycle is found
or asserted in this package.

There is also an exact relationship to the old narrow maps G. The second
path calculation in Section 2 has no path from q_(p,0), so every defined
step in (4) on a padded source actually uses the outer second carry one.
Consequently

    G_p(Sp C) = S(1-p) Fp(C) radially              (10)

whenever Fp(C) is defined. One block suffices at every time: it changes
phase but is not consumed. Thus any infinite broad F orbit embeds into
an infinite narrow G orbit by prefixing one block, adding 22 retained
digits. The converse follows from G being a restriction of F. Infinite
finite-seed existence is therefore equivalent for the broad and narrow
systems when initial width is unrestricted.

The same embedding preserves every return edge (5). It sends C -> D to
Sp C -> Sp D with the same block count k, since after 22k maps the output
is Sp Sp^k D=Sp^k Sp D. In particular fixed-return existence, or existence
of a finite cycle with mixed block counts, is equivalent between the
two systems when widths are unrestricted. This does not equate the two
systems at the same width: the old narrow width-eight census says nothing
about a broad center whose padded representative is wider than eight.

Combining (10) with the [exact one-pair reduction](base26-recurrent-centers.md)
also equates infinite finite-seed existence with the stripped A/B system.
Writing Sp=sigma_p Vp, stripping the stable exterior from (10) gives the
conditional identity A_p(Vp C)=V(1-p) Fp(C), where A_0=A and A_1=B.
These are existence equivalences and exact conditional transports, not
proofs of existence or termination on either side.

## 4. Modulo 25: a restriction on mixed block cycles

Since 26=1 modulo 25, reversal preserves value modulo 25. Equation (1)
gives

    F0(c) = 4c+12,       F1(c) = 4c+2        (mod 25).

Thus a pair of maps starting in phase zero is 16c; starting in phase one
it is 16c+20. The identity (1+15)^r=1+15r modulo 25 holds for every
nonnegative r. After 11k pairs, the output residues are respectively

    (1+15k)c,       (1+15k)c+20k.                  (6)

The sums of S0 and S1 are 280 and 220, congruent to 5 and 20 modulo 25.
Removing k blocks from (6) therefore forces each edge (5) to obey

    phase 0: d = c+5k(3c-1)  (mod 25),
    phase 1: d = c+15kc      (mod 25).           (7)

In particular every edge preserves c modulo 5. Around any finite cycle,
write K for the sum of its edge block counts. Equation (7) telescopes:

    phase 0: K(3c-1)=0 (mod 5),
    phase 1: Kc=0      (mod 5).                  (8)

If K is not divisible by five, c must be 2 modulo 5 in phase zero or
0 modulo 5 in phase one. If K is divisible by five, this obstruction
vanishes. A search restricted to one-block self-returns could therefore
miss cycles with total block count five. Equations (6)--(8) apply to both
second-overflow branches and every retained width; they are not inferred
from the bounded controls.

## 5. Odd widths: an additional modulo 27 condition

Reversal satisfies R_n(c)=(-1)^(n-1)c modulo 27. For odd n, one map
gives 4c+2p-Kp; for even n it gives Kp. Therefore after any positive
even number of alternating maps from an odd width, the value is 0 in
phase zero or 12 in phase one, modulo 27.

At odd width, opposite positions have the same sign in this alternating
sum, so the residue is determined by the radial word. The alternating
sums of S0,S1 are 0,24. An eleven-pair prefix reverses the sign of its
center; k prefixes contribute either zero (even k), or 0,24 (odd k).
Substitution into (5) gives, for every returned residual center D,

    phase 0: d=0 (mod 27),
    phase 1: d=12 (mod 27).                      (9)

Hence every source on an odd-width return cycle has this residue too.
For even widths, the alternating sum depends on opposite-digit
differences, so (9) is not transferred to radial states of that parity.

## 6. Finite checks and solver boundaries

The certificate exhausts all radial sources of widths zero through four,
in both phases, with a cap of 256 successful maps. There are 4,005 sources
per phase. It records every failure-time count, all encountered returns
at times divisible by 22, and a witness using the newly admitted branch
where available. The independent validator replays the entire census
using digit arrays, and separately checks literal padding and head
transport on both branches. Finite counts support implementation, not
the unbounded implications in Sections 2--5.

| Initial width | Radial sources per phase | Maximum maps, phase 0 | Maximum maps, phase 1 |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 3 | 0 |
| 1 | 26 | 13 | 8 |
| 2 | 51 | 7 | 13 |
| 3 | 1,326 | 24 | 31 |
| 4 | 2,601 | 30 | 37 |

All 8,010 sources fail before the cap and none produces a selected
return edge. The validator also checks 16,020 literal transport identities
using two opposite exterior digit splits, with all four phase/overflow
combinations represented.

The bounded SMT generator keeps all retained digits and both carry rows
at every time, including the formerly omitted terminal bit. Its six-bit
unsigned equations have no wraparound: each addition side is at most 51.
Canonical opposite-digit splits cover every radial source because the
first sum depends only on those sums. The final constraints can request
either any residual center or a radial self-return. Every SAT model must
pass direct integer replay. UNSAT and timeout/unknown responses are saved
as solver diagnostics, with query hashes and exact bounds; they are not
independently certified nonexistence results.

The retained [solver diagnostics](../results/compatible_center_returns_solver_probe.json)
use the broad domain. Phase-zero one-block self-return queries at widths
zero and one report UNSAT, as does the width-three query allowing any
residual center. Their timeout limits are one, one, and three seconds.
One-block self-return queries at phase-zero widths 8,12,24 and phase-one
width 16 all return unknown at ten-second limits. The phase-zero width-eight
five-block query also returns unknown at ten seconds. None yields a model.
The timeout does not exclude a center at any of these wider widths.

Before the branch union was identified, a preliminary one-second restricted
G-boundary scout returned unknown at widths 5,8,9,10,11,12,16,20,24, and
UNSAT at width zero. Those restricted diagnostics are superseded as a
search direction by the broader formulation, and are not theorem premises.

The frozen predecessor is `results/interface_checkpoint_verification.json`,
SHA-256 `1562310819206ba3f5e84a857aaf4f34bb99bd932b2ac24d7fc1b216abcd04bc`.
All 1,389 non-overview bindings remain unchanged. The certificate makes
no ordinary Lychrel existence or novelty claim.

```sh
python3 scripts/certify_compatible_center_returns.py
python3 scripts/validate_compatible_center_returns.py
python3 -m unittest tests.test_compatible_center_returns -v
python3 scripts/probe_compatible_center_returns.py
```
