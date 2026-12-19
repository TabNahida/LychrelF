# Critical Q heads: complete branches, image rigidity, and a base-122 exception

## 1. Results and scope

Write R_m for reversal of exactly m base-b digits, retaining zeros, and

    s=c+R_m(c),
    Q(c,m)=(s+R_m(s)+1,m+1), provided s<b^m.

The selected critical stationary heads A in bases 6, 122, and 140 have
respectively 2, 17, and 23 opposite digit sums. This note proves:

* The complete three-branch law for Q(A[c]), including both failures
  of the critical center domain. The outer Q always exists, and its
  output retains A exactly when the critical center map is defined.
* For bases 122 and 140, the exact radial Q-image language after
  A followed by any number of pairs b-1 is independent of that number.
  Each such pair has forced literal digits high=b-1, low=0. The residual
  center has at least two digits and starts with b-1. The same stable
  image language holds in base 6 after at least four tail pairs.
* In bases 6 and 140, if a Q image has a defined successor beginning
  with A, that image already begins with A. This all-width necessary
  condition makes departure from A permanent within an actual orbit.
* The preceding rigidity is false in base 122. An explicit literal
  orbit reaches A for the first time at its second map, with widths
  35, 36, and 37. Thus a temporal stripping argument that works in
  bases 6 and 140 cannot be transferred unchanged to base 122.

These results classify a narrower architecture; they do not construct
an infinite finite Q seed or an ordinary Lychrel number. The critical
map remains exactly equivalent to the raw core after adding a leading
digit, as proved in [the frozen transport theorem](auxiliary-head-embeddings.md).
The base-122 exception concerns entry into a critical head, not a new
independent persistence map or a proved departure-and-reentry cycle.

The frozen predecessor is `results/transport_checkpoint_verification.json`,
SHA-256 `26e9af7d4f08a2276aa75f7a023d6abef7d872e0b1493084646c12920d7d12d6`.
Its 1212 non-overview bindings are preserved. This package adds new files.

## 2. The last column of a first-entry critical head

Consider any stationary even-base Q head whose final carry state is

    B=(0,1,1,0,b-1),

and whose preceding state is not B. This specifies the orientation;
some other selected critical rays end at (1,0,0,1,0), and are outside
the present head formula. Let the preceding state be (a,d,e,f,k),
the last input pair sum be u, and the intermediate first-sum digits
be z,Z. The final first carries are zero and one, so

    z=u+a,       Z=u+1-bd.

The final pending high output digit gives

    z+Z-bf=b-1.

If d=1, legal digits force a=0,u=b-1,Z=0,z=b-1; the second low
carry and stationary output then force e=1,f=0,k=b-1. The preceding
state would be B, contradicting first entry. Thus d=0. The alternative
f=1 would force u=b-1,a=0 and Z=b, which is invalid. Therefore f=0,
and 2u+a=b-2. Since b is even and a is a bit,

    a=0,       u=r=b/2-1.

The outgoing second low carry is one, so e=1; the low output digit
is zero. Stationarity gives k=r. Consequently the normalized output
flanks D,J satisfy

    highest_digit(D)=0,       lowest_digit(J)=r.          (1)

This is an unrestricted column argument, not a finite-base observation.

## 3. Exact literal output in every center branch

Let L be the head length and K=b^L. The frozen head constants are

    U=sum A_i*b^i,       V=sum A_i*b^(L-1-i),
    U+R_L(V+1)+1=K+D,
    V+1+R_L(U)=bJ+(b-1),
    0<=U,V+1,D,J<K.

The last symbol is r, so V mod b=r, and adding one to V does not
propagate. With (1), these identities also give

    U+R_L(V)+1=D+(b-1)b^(L-1),
    V+R_L(U)=bJ+(b-2).                                  (2)

Take an arbitrary center (c,m), including m=0. Set

    M=b^m,       e,h=divmod(c+R_m(c),M),
    z=h+R_m(h)+1.

For every legal exterior digit split, the first outer sum is

    (V+e)b^(m+L)+hK+U.

It fits width m+2L, since V+1<K and both remaining blocks fit. Thus
Q(A[c]) always exists. Reversing this sum, adding it again and adding
one yields the following exact literal flanks and width-(m+1) center:

| Branch | Low L-digit flank | High L-digit flank | Center value | Last head pair |
| --- | --- | --- | --- | --- |
| e=0 | D+(b-1)b^(L-1) | J | (b-2)M+z-1 | r+b-1 |
| e=1 and z<M | D | J | (b-1)M+z | r |
| e=1 and z>=M | D | J+1 | z-M | r+1 |

All earlier head pairs stay unchanged. In the last branch, the carry
from the center increments J's low digit r, with no further carry.
All blocks fit: D<b^(L-1), r+1<b, 1<=z<=2M-1, and the first
branch's center is at most bM-2. These inequalities include M=1.

The middle branch is precisely the frozen critical map F_crit.
Since the three last-pair values are distinct for b>=4,

    output head equals A  iff  F_crit(c,m) is defined.     (3)

Equation (3) is output-pattern equivalence. It is not equality of
outer and inner source domains: the outer source domain includes all
three branches. Once an actual trajectory preserves A, its literal
center follows F_crit and therefore retains the raw-core difficulty.

## 4. Exact residual image language and forced literal tails

Use the exact radial Q-image recognizer from
[auxiliary image restrictions](auxiliary-image-restrictions.md). Its
state is (alpha,beta,a,c,p): two outside second-addition carries,
two outside first-addition carries, and a pending low output digit.
After reading A in either base 122 or 140 the complete state set is

    S={(1,0,a,c,0): a,c in {0,1}}.                        (4)

In base 6 it is initially {(1,0,0,0,0)}. These finite head calculations
are included in full in the certificate and can be independently
reconstructed from the recognizer's column equations.

For a state in S, the next high literal target digit v is paired in
the second-addition inverse with pending zero. If the inward carries
are alpha',beta', their equation is

    v+1=beta'+b*alpha',
    intermediate opposite sum=-1+b*alpha'.

Nonnegative intermediate sum forces alpha'=1 and hence v=b-1,
beta'=0. Thus any residual center of at least two digits starts with
b-1. If its next radial pair is b-1, the low literal digit must be
zero. The second carries and pending digit return to (1,0,0).

Put b=2q. The exact remaining first-carry transitions under this tail
pair are:

| (a,c) | Allowed next (a',c') |
| --- | --- |
| (0,0) | (0,1) |
| (0,1) | (0,1), (1,1) |
| (1,0) | (0,0), (1,0) |
| (1,1) | (1,0) |

Indeed integrality forces c'=1-a, the reconstructed source pair sum
is q(1+c+a')-1, and its first-sum digits are

    q-1+a+q(c-a'),       q-a+q(a'-c).

Testing their ranges 0 through b-1 gives exactly the displayed table,
for every q>=1. Therefore S maps to itself. Starting from (0,0), the
successive sets have sizes 1,1,2,3,4, then remain S. This proves the
stabilization for all tail lengths, not only a checked interval.

An empty residual is impossible because its closure uses p-alpha+b*beta=-1.
A one-digit residual would require the second inward carries to meet,
contradicting their forced values (1,0). A two-digit residual is exactly

    [(b-1),d],       d in {1,3,5,...,b-1},                 (5)

at S: its center equation requires d-1 to be even, and the free first
carry pair supplies a legal original center for every such d. The
recognizer includes exact finite-center acceptance, so (5) is sufficient
as well as necessary for the residual radial language.

This freedom is larger than the literal F_crit image of one digit.
For even b, such an input x has h=2x-b even and F_crit's low digit
2h+1 is 1 modulo 4. Equation (5) also admits low digits 3 modulo 4.
These are possible image entry states, not an alternative continuation
law for a trajectory that keeps A.

## 5. Backward head persistence in bases 6 and 140

Intersect two exact prefix relations:

1. The forward Q carry transducer emits A from its source radial word.
2. That source radial word belongs to the Q-image recognizer.

A product state consists of the five forward carries/pending digit,
the five source-image carries/pending digit, and a bit recording whether
any source pair has differed from the corresponding pair of A. Start
at both forward Q roots and the image recognizer's empty-prefix state.
For each required output symbol, enumerate all source symbols 0..2b-2,
all legal forward transitions emitting it, and every matching image
transition. Keep every product state. No center closure is assumed.

The complete calculation ends with:

| Base | Head pairs | Final product states | States with a differing source prefix |
| ---: | ---: | ---: | ---: |
| 6 | 2 | 1 | 0 |
| 122 | 17 | 14 | 10 |
| 140 | 23 | 4 | 0 |

All layer states, rather than only their counts, are recorded. Empty
deviating states at the final layer prove the necessary prefix claim
for sources with at least 2L digits, independently of their center width.
There is no omitted shorter boundary: Section 4 says an output with A
needs at least 2L+2 digits, so its source already has at least 2L+1.

Therefore, in bases 6 and 140, if Q^t(C) begins A with t>=2, every
Q^u(C) for 1<=u<=t begins A. Apply the product condition repeatedly
to the preceding image. Equation (3) then gives the exact F_crit
evolution of the center throughout that interval. A departure from A
cannot be followed by recovery later in the same actual Q orbit.

This statement is about the selected A and the two specified bases.
It does not prove termination, exclude initial entry at time one, or
classify a trajectory that never carries A.

## 6. A literal base-122 counterexample to backward persistence

The following decimal values have the separately specified retained
base-122 widths. Both arrows are actual, defined Q maps:

    (3542541852974267854442105111775921373851458990272822061132181561885045,35)
       -> (20643283795185208584837328667642942011996932820541104264899420941325773992,36)
       -> (2518479921072659206892145489385638274070638593312706334364872396510322502336,37).

The middle state's first 17 radial pairs are

    W=(119,126,111,141,82,77,88,66,109,146,72,36,49,144,197,90,121).

The final state's first 17 pairs are the selected head

    A=(119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60),

and its residual center is (1801088,3). Thus an actual Q image without
A has a successor with A. The example was obtained by closing a
deviating product path and reconstructing a literal predecessor; the
ten unclosed paths alone were not used as existence witnesses.

The starting state also lacks A. This example establishes late entry,
not departure followed by reentry, and does not imply indefinite
survival. Its purpose is to retain the failed generalization explicitly
and keep base 122 distinct from the two rigid cases.

## 7. Reproduction and remaining obligations

```sh
python3 scripts/certify_critical_head_defects.py
python3 scripts/validate_critical_head_defects.py
python3 -m unittest tests.test_critical_head_defects -v
```

The generator records complete carry products and head image sets,
all three branches for every radial center of widths zero through two
in the three primary bases, selected wider controls, and both extreme
exterior splits. Additional tests check the algebra in bases 36, 62,
68, and 86. These literal controls check implementation and boundaries;
the block identities and finite-language completeness prove the stated
all-width claims. No survival-cap census is used here. The independent
validator imports neither producer arithmetic nor either transducer.
It reconstructs both local relations by enumerating all sixteen inward
carry quadruples, solving for the source pair sum, and checking literal
digit ranges. It rebuilds all 3507 product-layer states and exact tail
languages, replays all 1752 literal controls and both counterexample
maps, and checks every source binding. The unrestricted column argument,
block identities, and logical passage from necessary paths to all-width
obstructions remain explicit written proof obligations.

The new branch law makes center-domain failures and their exact head
defects available for future temporal analysis. In base 122 the next
open question is which nonstationary head phases can recur from a fixed
finite seed while every domain remains valid. The isolated entry
counterexample does not settle that question. Persistent stationary
critical tails still lead to F_crit and its raw-core conjugacy.
