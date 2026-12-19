# Exact finite images after a base-122 twisted block

## 1. A finite-center condition, with a constructive converse

Retain n base-122 digits, including zeros, and write M=122^n. The
[broad center map](compatible-higher-periods.md) is

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1),    0<=h<M.       (1)

Radial words include opposite digit sums and the actual middle digit
at odd width. Define digit complementation J_n(c)=M-1-c and

    P=(199,109,129,116),
    Pbar=(43,133,113,126),
    U(C)=P[J(C)].                                    (2)

Thus U adds eight digits and complements the retained center. Squaring
U gives the full stationary padding S=P Pbar. This note determines the
exact residual image language L:

    C belongs to L
      iff U^k(C) is the radial image of some finite Fhat source,
      for any specified positive integer k.                     (3)

The same L works for every k>=1. Every accepted C of width n has a
constructible witness of width n+7 mapping to U(C). Thus increasing
the padding beyond one half-block does not admit any extra residual
centers. No zero-block analogue is asserted: the empty center belongs
to L but cannot itself be an image, since Fhat always increases width.

In particular every vertex on a cycle of positive U-block growth
returns must belong to L. This gives a necessary filter that retains
exact finite central closure. Membership is not persistence: the empty
center is accepted, but its Fhat orbit has only four successful maps.

The filter also excludes a genuine finite return edge from any cycle.
For the width-twelve radial centers

    C=(138,171,6,178,49,227),
    D=(197,150,144,186,226,188),

eight literal maps give Fhat^8(C)=U(D) radially. Yet C is not in L,
whereas D is in L. Thus this valid finite edge cannot belong to any
cycle of positive U-block returns, including cycles that evade the
modular filters. The carry-image obstruction is stronger here than
observing that this particular edge fails to return to its source.

## 2. Inverting the two additions

Undo the final complement in (1). The uncomplemented image is

    G(c)=9M+h+R_n(h).

The first addition has outside carries (1,1), the second (0,f), and
the highest image digit is 9+f, where f is either zero or one. A
recognizer state is q=(alpha,beta,a,c,p): outside second carries,
outside first carries, and a pending low output digit. The first
radial symbol s of Fhat's output becomes 242-s after complementation.
Every initial inverse state is therefore exactly

    (0,f,1,1,242-s-9-f),
    f in {0,1},    0<=242-s-9-f<122.                (4)

For a later symbol s, put sG=242-s. The pending low output digit p
is paired with a high output digit v, and the next pending digit w
satisfies v+w=sG. For the next second carries A,B,

    v=p-alpha-122 beta+122 A+B,
    w=sG-v,
    H=p-alpha+122 A.                              (5)

H is the sum of the two first-addition digits h_low,h_high. If the
next first carries are D,E, their difference is

    delta=E+122 D-a-122 c,
    h_low=(H-delta)/2,    h_high=(H+delta)/2.        (6)

The original source's opposite digit sum is

    T=h_low-a+122 D.                              (7)

Require v,w,h_low,h_high to be digits, H-delta even, and 0<=T<=242.
The next state is (A,B,D,E,w). Enumerating all sixteen next carry
choices is complete. Conversely, each surviving T has a legal source
digit split, independently at each pair. These equations therefore
give exact inverse columns, not a necessary relaxation of them.

The independent checker instead enumerates every literal high digit v
and obtains (A,B) by quotient and remainder of
v-p+alpha+122 beta. It then reconstructs the first addition. The two
implementations share the addition identities, but not carry enumeration.

## 3. Closing the actual center

If the target has a middle digit m, its uncomplemented digit is 121-m.
Use (5)--(7) with v=121-m and require A=B and D=E. The last source
pair has sum T. Both carry fronts then meet: the original source has
even width, with no unprocessed middle digit.

If the target has even width, the source has one middle digit x. Its
first sum digit h and the pending second output p satisfy

    h=2x+a-122 c,
    p=2h+alpha-122 beta.                           (8)

There is acceptance exactly when an integer x in 0..121 and h in
0..121 solve (8). The checker enumerates x directly. The producer
solves the two parity conditions backwards. For an output of one
digit the only possible empty source gives Fhat(0,0)=(112,1); an
empty output has no source.

Equations (4)--(8) prove soundness and completeness of the finite-word
recognizer for every retained width. Arbitrary outside carries at the
central cut would not suffice for (3).

## 4. Why every positive half-block has the same residual language

For r equal to 9 or 112 define the sixteen-state frontier

    I_r={(alpha,beta,a,c,r+alpha-beta): all four carries are bits}.

Complete inverse-column propagation gives

    root --P--> I_112,       root --P Pbar--> I_9,
    I_9  --P--> I_112,       I_112 --Pbar--> I_9.     (9)

Every reachable layer, including the root alternatives in (4), is
stored and independently reconstructed. These are exact finite prefix
computations; they omit no possible literal source splits.

Complement a state by

    K(q)=(1-alpha,1-beta,1-a,1-c,121-p).             (10)

Complementing the intermediate and source digits in their addition
columns proves, directly from (5)--(8), that K maps an inverse path
reading W to a path reading J(W), with equivalent central acceptance.
It sends I_112 to I_9. For example the underlying first-column identity
transforms as

    (242-T)+(1-a)-122(1-D)=121-(T+a-122D).

The second-column identity transforms in the same way. Thus the
residual language after an odd number of alternating P,Pbar prefixes,
with the remaining target complemented, is precisely the language
from I_9 without complementation. The same is immediate after an even
number of prefixes by (9). This proves (3) for every positive k.

Keep one inverse path to each reachable state while reading U(C),
then use an accepting center closure. The recorded T values and the
possible middle digit construct a genuine source. Its width is exactly
width(U(C))-1=n+7. This is a constructive converse to the image test,
not merely a nonempty unrestricted-carry path.

## 5. The complete deterministic recognizer and finite counts

The inverse NFA has 1,952 possible states: sixteen carry choices and
122 pending digits. All occur in the complete residual subset graph.
Determinization from I_9 closes at 23,025 states and 5,595,075 labelled
transitions. Exact even-width and middle-digit acceptance labels are
retained in the canonical digest. Both producer and checker rebuild
the full graph; no state cap is used in the certified run.

| Retained width | Accepted radial centers | All radial centers |
| ---: | ---: | ---: |
| 0 | 1 | 1 |
| 1 | 1 | 122 |
| 2 | 122 | 243 |
| 3 | 122 | 29,646 |
| 4 | 15,006 | 59,049 |
| 5 | 15,126 | 7,203,978 |
| 6 | 1,860,256 | 14,348,907 |
| 7 | 1,874,896 | 1,750,566,654 |
| 8 | 230,567,800 | 3,486,784,401 |
| 9 | 232,368,400 | 425,387,696,922 |

The counts are exact language counts, not counts of infinite seeds.
An exploratory determinization capped at 5,000 states stopped after
2,325 expanded states, with 5,007 discovered states. It was incomplete.
A later cap of 30,000 was not reached; the final certified builders
run to closure without that cap. The failed cutoff is not used as a
proof premise.

The canonical digest serializes a little-endian 32-bit state count,
then each BFS state: a 16-bit subset size, sorted 16-bit NFA codes
16p+8alpha+4beta+2a+c, its 243 32-bit targets, one even-acceptance
byte, and a 16-byte little-endian middle-digit bit mask. BFS, symbol
ordering, serialization and counting conventions are intentionally
shared. Only inverse-column arithmetic is independently implemented.
The graph is regenerated, not inferred from a digest alone.

## 6. Modular filters for half-block cycles

The [full-block residue proof](base122-center-return-residues.md)
gives Fhat(c)-95=-4(c-95) modulo 121. Since sum(P)=553=69 modulo
121 and complementation sends c to -c in this modulus, U(c)=69-c.
Its fixed residue is also 95. Consequently an actual k-half-block
return C -> D, with Fhat^(8k)(C)=U^k(D) radially, obeys

    d-95=46^k*(c-95)                        (mod 121),
    46=-4^8                                (mod 121). (11)

The order of 46 modulo 11 is ten. Also 46^10=1+11*3 modulo 121,
so its order modulo 121 is 110. For a cycle with total half-block
count K, composition of (11) therefore forces c=95 modulo 121 if
10 does not divide K, or c=7 modulo 11 if 10 divides K but 110 does
not. Multiples of 110 escape this particular filter.

At odd retained width every positive even-time Fhat output is 112
modulo 123. P has alternating sum 103 and four pairs, so
U(c)=103-2-c=101-c modulo 123. This also fixes 112. Every odd-width
return target therefore remains 112 modulo 123, whether k is even
or odd. No even-width radial modulo-123 statement is made. The CRT
values from the full-block proof apply with the new divisibility cases.
The checker exhausts all 121 residues and two full periods of K,
26,620 cases; the group-order and binomial arguments cover all K.

## 7. Verification and limits

The certificate records all exact prefix frontiers, the complete-DFA
digest and count table, and every accepted small residual's actual
preimage. Controls cover all 30,012 radial residuals through width
three, with 246 witnesses of width n+7. Independent literal arithmetic
also exhausts all 89,061 target radial words through width four and
all possible preimage radial sources at the preceding width. The two
sets agree exactly, including empty words and both center parities.
An additional test independently replays the displayed eight-map edge
and verifies its failed source-image membership.

```sh
python3 scripts/certify_base122_center_images.py
python3 scripts/validate_base122_center_images.py
python3 -m unittest tests.test_base122_center_images -v
```

The frozen predecessor is `results/boundary_checkpoint_verification.json`,
SHA-256 `3015e952fde13693880779869aa6381cdb5f0268879d6986c647f6eff1a4a2bf`.
All 3,122 non-overview bindings are preserved. Image admissibility and
the modular filters can prune a cycle search, but neither establishes
a cycle, termination, or a new ordinary Lychrel number.
