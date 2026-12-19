# Exact spatial padding and finite-center dynamics in base six

This package extends the frozen [temporal buffer theorem](temporal-plateau-buffers.md) with an exact formula for every finite center. All formulae use retained widths, including leading zeros. The failed front closures and bounded searches below are distinguished from the all-width identities. The predecessor is results/radial_checkpoint_verification.json, SHA-256 `1363f8e2cb4f50c86231f18a652fef903e4bab55baff5f2fb8620a7505d7903c`; all 1068 non-overview bindings are preserved.

## 1. Scope and notation

For a nonnegative width-m word r, let R_m(r) reverse exactly m base-six digits. Define

    H(r)=r+R_m(r)+1,
    P(r)=H(r)+R_m(H(r)), retained width m+1,

where P is defined only when H(r)<6^m. At width zero, r=0 and R_0(0)=0, so P(0/0) is undefined.

Let S_j be the three 24-pair patterns in docs/temporal-plateau-buffers.md, with j read modulo three. The notation S_j ⊙ r denotes any width-(48+m) word whose first 24 disjoint opposite digit sums equal S_j and whose remaining width-m center is r. Every legal split of a prescribed sum into two base-six digits is allowed. Statements of equality between radial descriptions mean equality of opposite sums and the remaining center, not an arbitrary choice of literal flank digits.

Write

    r+R_m(r)+1=e*6^m+h,       e in {0,1}, 0<=h<6^m.             (1)

The value e is the exact overflow bit of the inner addition, even when P(r) is undefined. Define T_(j+1,e) to be S_(j+1) with its last sum 6 replaced by 6+e.

The all-center identity is

    P(S_j ⊙ r) = T_(j+1,e) ⊙ (h+R_m(h)+e*6^m),              (2)

where the new center has width m+1. The outer map is always defined. Formula (2) holds for every finite m, including zero, every center, and every legal exterior digit split.

If e=0, then P(r) is defined and (2) specializes to the exact radial padding identity

    P(S_j ⊙ r) = S_(j+1) ⊙ P(r).                            (3)

There is no requirement on the first radial sum of r. If e=1, the inner map alone fails, but the added block absorbs that overflow: its innermost output pair sum becomes 7, and an extra 6^m is injected into the new center.

## 2. A direct algebraic proof

Set L=24 and K=6^L. For the input block define the two unnormalized sum polynomials

    A_j=sum_(i=0)^(L-1) S_(j,i)*6^i,
    B_j=sum_(i=0)^(L-1) S_(j,i)*6^(L-1-i).

The entries S_(j,i) are opposite digit sums and may exceed 5. For every legal split into actual flank digits, direct reversal gives

    V+R_(m+2L)(V)+1
      =A_j+1+6^L*(r+R_m(r))+6^(m+L)*B_j.                  (4)

The split has disappeared. For all three fixed patterns, the following exact identities and bounds hold:

    A_j+1=K+alpha_j,
    0<=alpha_j<K, 0<=B_j<K, B_j divisible by 6,
    D_j=alpha_j+R_L(B_j),
    D_j+6^(L-1)<K,
    B_j+R_L(alpha_j)=6*Q_j,       0<=Q_j<K.                (5)

All entries in this table are exactly 24 base-six digits, in most-significant-first order; leading zeros are retained.

| j | alpha_j | B_j | D_j | Q_j |
| --- | --- | --- | --- | --- |
| 0 | 024341552145422105104302 | 113302011224541255033430 | 103112544335244215312013 | 032110351245352255422125 |
| 1 | 024341541033230412323244 | 342324304132330145033430 | 103112522110502220150531 | 122505152220510033422125 |
| 2 | 024341252125524512100153 | 302000214425521303033430 | 103111555255453324100400 | 105300143425544255522125 |

Because B_j ends in digit zero, B_j+e still fits in L digits, and

    R_L(B_j+e)=R_L(B_j)+e*6^(L-1).                         (6)

Substituting (1) and (5) into (4) yields the exact concatenation

    H(V)=alpha_j+6^L*h+6^(m+L)*(B_j+e).                    (7)

Its three blocks fit their retained widths. In particular H(V)<6^(m+2L), so the outer P map is defined without an assumption about the center. This also follows from the outer sums 1,3,2, all at most 4.

Reverse the three blocks in (7), add, and apply (5)-(6):

    P(V)
      =D_j+e*6^(L-1)
       +6^L*(h+R_m(h)+e*6^m)
       +6^(m+L+1)*Q_j.                                    (8)

The low flank fits L digits by (5). The middle value is less than 3*6^m, so it fits m+1 digits and cannot carry into Q_j. Thus (8) is a literal digit decomposition, not merely a congruence.

The opposite sums obtained by pairing the L low digits of D_j with the reversed L high digits of Q_j are exactly S_(j+1). Adding e*6^(L-1) changes only the innermost low flank digit, from 1 to 1+e. It therefore changes only the last opposite sum, from 6 to 6+e. This proves (2).

The proof needs only the finite integer checks in (5) and the displayed block pairings. It does not infer finite-center validity from an infinite transducer path.

## 3. Independent carry-profile explanation

The existing necessary five-coordinate state is (c,d,e_f,f,k), with low incoming/high outgoing carries for the first and second additions and one pending high output digit. Its actual roots are (1,0,0,f,f), f=0,1. The symbol e_f here is a carry coordinate, distinct from the center overflow bit e in (1).

Enumerating all paths through exactly one 24-pair block gives the same four residual profiles for all temporal phases:

| Residual state | Output radial word |
| --- | --- |
| (1,0,0,0,0) | S_(j+1) |
| (1,0,0,1,1) | S_(j+1) |
| (1,1,0,0,1) | S_(j+1), last sum replaced by 7 |
| (1,1,0,1,2) | S_(j+1), last sum replaced by 7 |

All first 23 outputs are fixed. Exact finite-center coupling identifies the second coordinate with the overflow bit e in (1). When e=0 the two residual states are precisely the original roots. When e=1 the pending high digit includes the additional one, producing the extra 6^m in (2). This independently explains the two branches, while the algebra above proves the exact finite-word identity.

## 4. A concrete first defect

A one-digit central zero evolves under the standalone inner map as

    0/width1 -> 2/width2 -> 35/width3.

At the next inner step,

    35+R_3(35)+1=246=216+30,
    30+R_3(30)+216=276, retained width4.

Thus the first two inner maps use e=0 and the third uses e=1. Starting with k>=1 copies of S_0 around a central zero, after three outer maps the exact radial description is

    S_0^(k-1) + (S_0 with its last sum replaced by 7)
      + radial data of 276/width4.                         (9)

The last inner radial sums are (1,5). The first defect is at zero-based depth 24k-1. The output width is 48k+4, so width minus twice that depth equals 6. Only three disjoint pairs remain from the first defect to the center; a four-pair defect-window theorem cannot be started at this point without additional treatment.

Formula (9) follows by applying (3) through every outer whole block. A remainder that still contains another S_j block has a defined P map, so the overflow branch is reached only at the innermost block at this step.

## 5. Two rigorous terminal-prefix bounds

Any actual width-at-least-eight word whose first four radial sums are (3,6,5,4) can make at most three further successful P maps. The same bound holds for prefix (3,6,5,2).

To prove this, start from the indicated four-pair word. For each reachable four-pair word, enumerate all length-four paths from both actual carry roots and retain every resulting four-pair output. Whenever an actual P map is defined, its four-pair input and output necessarily form an edge of this graph. Center-incompatible paths remain included, so their presence can only weaken the bound.

The complete graphs are:

| Start | States | Edges | Longest path from start |
| --- | ---: | ---: | ---: |
| (3,6,5,4) | 15 | 16 | 3 |
| (3,6,5,2) | 23 | 26 | 3 |

Both are acyclic. The stored integer rank of each state satisfies rank(q)=max({0} union {1+rank(q') : q->q'}). It strictly decreases along every possible actual map, proving the bound for every finite center. Merely retaining (3,6,5) does not suffice: its complete graph has 151 states, 261 edges, and 70 cyclic vertices.

For canonical one-block seeds, observed first arrivals at an incorrect outermost sum are:

| Initial temporal phase | First arrival time | Width | Current phase | First four sums |
| --- | ---: | ---: | ---: | --- |
| 0 | 113 | 162 | 2 | (3,6,5,4) |
| 1 | 121 | 170 | 2 | (3,6,5,4) |
| 2 | 78 | 127 | 2 | (3,6,5,2) |

These arrivals are finite computations. We have not proved that every canonical k-block seed reaches one of the terminal prefixes.

## 6. Why the attempted moving-defect proof is incomplete

A first-defect state was modeled as temporal phase, position modulo24, and the next d radial sums, with a long exact pattern prefix before the defect. Keeping all necessary carry paths is essential.

The direct d=4,5,6 explorations retained respectively 361,692,938 states and 597,1165,1547 edges. They also found legitimate necessary paths whose next first mismatch lies one pair farther inward. Such a path leaves only d-1 known sums after the new mismatch. The old d-pair state cannot represent it, and dropping it would invalidate a termination proof. The reported retained-edge ranks therefore do not prove a global result. The durable certificate records an independently replayed actual witness: phase zero, 61 protected pairs, defect window (7,2,4,8), and an empty center. The next actual map first differs from phase one at depth62. Only three of the65 known output sums remain after that new first defect, so a state requiring four sums cannot be constructed from the known window alone. The input pattern value at depth61 is9, confirming that its first defect really is there.

Enumerating one additional unknown input pair reaches the explicitly declared 1000-state cap for d=4,5,6. A d=4 diagnostic at cap5000 still reaches the cap and encounters inward movement by two pairs, so one extra pair does not even guarantee sufficient context. Three-map blocks likewise leave context-incomplete branches. Keeping an anchor that never moves inward avoids this omission, but the conservative state exploration reaches caps; for d=4 an all-pattern window also becomes reachable, losing the defect itself.

The numerical state counts in this section are discovery records, not additional certified exclusions; only the explicit context-loss witness is part of the durable validator. These are failures of the chosen abstractions, not exclusions of finite-center growth, and not proofs that the canonical family always terminates. No linear upper bound on all canonical lifetimes has been established.

## 7. Bounded search for a growing exact return

For each temporal phase j and every radial center of width m=0,...,8, an exact digit-array computation started from S_j ⊙ R, made 48 P maps, and tested whether the output had radial form S_j^2 ⊙ R', where R' has the same retained width m. Such an edge R->R' is an exact finite-center growth return. Formula (3) shows why a directed cycle of these edges would be sufficient for indefinite continuation: if one edge has 48 defined inner maps, then every additional enclosing S_j block evolves by (3) throughout those maps. Since 48 is divisible by three, its final temporal phase is again j. Consequently, for every k>=1,

    P^48(S_j^k ⊙ R)=S_j^(k+1) ⊙ R'.                     (G)

Following a directed center cycle in (G) would increase the block count indefinitely and prove an infinite compressed plateau for one finite seed. This is a sufficient criterion; an infinite plateau need not have such a cycle. No such cycle was found in the bounded search below. The search also does not cover returns after96 or more maps, or changing center widths.

The counts of radial centers are 11^(floor(m/2))*6^(m mod2):

| m | Centers per phase | Centers surviving 48 maps | Growth-return edges |
| --- | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | 6 | 6 | 0 |
| 2 | 11 | 11 | 0 |
| 3 | 66 | 66 | 0 |
| 4 | 121 | 121 | 0 |
| 5 | 726 | 726 | 0 |
| 6 | 1331 | 1331 | 0 |
| 7 | 7986 | 7986 | 0 |
| 8 | 14641 | 14641 | 0 |

Every row holds separately for all three temporal phases: 74667 inputs in total. Canonical digit splits suffice to enumerate radial dynamics because V+R_m(V), and hence every subsequent actual iterate, depends only on the radial sums and any central digit. No conclusion about center width9 or above is drawn.

## 8. A modular necessary condition for odd-center growth cycles

Modulo35, 6^2=1. Therefore R_m(V)=6^(m-1)*V modulo35, and every defined P step satisfies

    P(V)=4V+2 mod35,             m odd,
    P(V)=14V+7 mod35,            m even.                    (10)

A step increases the retained width by one. Composing two steps gives

    P^2(V)=21V mod35,            initial m odd,
    P^2(V)=21V+30 mod35,         initial m even.             (11)

Both two-step affine maps are idempotent modulo35. Thus (11) remains the residue formula for every positive even number of successive defined maps.

For all three patterns, A_j=0 mod35. At odd total width, the two positions of an opposite pair have the same parity, so radial sums determine the value modulo35. Inserting one whole24-pair block adds A_j and shifts the center by 24 digits; 6^24=1 mod35. Consequently the input S_j ⊙ R and output S_j^2 ⊙ R' have residues R and R' respectively when the center width is odd.

Every 48-map growth edge at odd center width must therefore satisfy

    R'=21R mod35.                                           (12)

All targets are divisible by7. Any directed cycle, in particular a same-radial-center growth return, must have every center divisible by7. Modulo5 there is no additional restriction: multiplication by21 is the identity. This is only a necessary condition and does not contradict the zero-edge bounded search. For even center width, radial sums alone do not determine the residue modulo7, so the odd-width argument must not be transferred unchanged.

## 9. Verification and reproducibility

The certificate schema is `senary-center-dynamics-v1`. It binds the English proof document, producer module and script, independent validator, C++ search source, focused tests, frozen mathematical dependencies, and predecessor checkpoint by SHA-256.

- `lychrelf/senary_center_dynamics.py` constructs the exact constants, full boundary profiles, terminal graphs and ranks, actual context-loss witness, and finite controls.
- `scripts/senary_center_growth_search.cpp` enumerates the 74667 radial-center/phase inputs with exact digit-array arithmetic. Its explicit maximum supported center width is8. The producer compiles it in a temporary directory; no binary is committed.
- `scripts/certify_senary_center_dynamics.py` writes `results/senary_center_dynamics_certificate.json.gz` deterministically, including the bounded C++ search results.
- `scripts/validate_senary_center_dynamics.py` imports no arithmetic from the new producer. It reconstructs all block constants, independently solves all four-column carry equations and complete terminal-graph closures, verifies every rank, and checks the modular affine maps on every residue modulo35. Its default also replays every declared finite control and all74667 growth-search inputs using literal integers.
- `tests/test_senary_center_dynamics.py` checks preservation and meaningful certificate mutations: omitted overflow paths, altered constants or emitted sums, missing terminal edges, incorrect ranks, falsely closed context, false modular or search scope, and unsupported infinite-seed claims.

Run from the repository root:

```sh
python3 scripts/certify_senary_center_dynamics.py
python3 scripts/validate_senary_center_dynamics.py
python3 -m unittest discover -s tests -p test_senary_center_dynamics.py -v
```

A smaller diagnostic replay is available:

```sh
python3 scripts/validate_senary_center_dynamics.py --growth-replay-width 4
```

That option replays615 growth inputs and reports the other74052 as unreplayed larger controls; it reports `senary_center_dynamics_partial_control_replay` and does not overwrite the full validation artifact. The default width8 reports `senary_center_dynamics_independently_verified` only after replaying every bounded growth result. The Python module's structural-only entry point also uses a separate status and makes no claim of replaying controls.

The all-center literal padding controls comprise167961 center/phase cases with center widths0 through6, plus3000 reproducibly randomized legal flank splits with centers of widths0 through128. Width zero, both center parities, and both overflow branches are included. Random seed20261019 gives1511 no-overflow cases and1489 overflow cases. The validator additionally replays all three canonical handoffs and the first reinjection identity for one, two and three enclosing blocks. Terminal graphs use state cap1000 and boundary relations use path cap20000; neither is reached. A truncated terminal graph is explicitly marked incomplete and has no termination bound.

The finite controls support implementation correctness. The universal content of (2) comes from the block algebra in Section2, the all-width terminal bound from the complete necessary graphs, and the growth-cycle sufficiency lemma from repeated application of (3). Neither this document nor its tests prove an infinite plateau for a fixed finite word, a normalized core cycle, or an ordinary Lychrel number.
