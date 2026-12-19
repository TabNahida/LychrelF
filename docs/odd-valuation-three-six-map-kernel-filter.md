# A uniform killed kernel and the exact limit of a six-map filter

## Result and scope

Put b=2m+1, with m=1 modulo 8 and m>=9. For every odd
T in [1,2m-1], start retained-width Q at

    K3(T)=2T(b+1)+1, width 3,
    Q(x,n)=(v+R_n(v)+1,n+1), v=x+R_n(x)<b^n.

The complete first-failure classification through six maps is:

* T=2m-1 first fails at map two, for every such m.
* Nineteen additional (m,T) pairs first fail at map six, listed below.
* Every other kernel has all six maps defined. In particular, no
  kernel first fails at map one, three, four, or five.

| m | Parameters T first failing at map six |
| ---: | :--- |
| 17 | 15 |
| 25 | 47 |
| 41 | 37 |
| 57 | 109 |
| 65 | 5, 13 |
| 73 | 33, 97, 115 |
| 81 | 67, 77 |
| 97 | 117 |
| 105 | 61, 153, 179 |
| 113 | 207, 221 |
| 137 | 97 |
| 145 | 139 |

Consequently, for every m>=153 in this congruence class, a six-map
undefinedness filter deletes exactly one of the m width-three kernels.
This is an unbounded statement obtained by exact symbolic carry
propagation. The finite controls below are supplementary.

The statement does not require a stationary root, positivity, or a
single critical site. Where the D4 return-graph hypotheses apply, it
gives actual missing edges because an edge requires 2L>=6 defined
maps. Surviving six maps does not assert an edge, later survival, or
stationary entry. The exceptional base's mixed-width graph is already
empty by the stronger separate center-closure theorem; this note does
not replace that proof.

## A direct proof for the universal killed vertex

Digits are written least significant first. At T=2m-1,

    K3(T)=[2m-2,2m-2,1].

The first addition in Q has digits

    [2m-1,2m-5,2m],

and no final carry. Adding this word to its reversal with incoming
one gives

    Q(K3(T),3)=[2m-1,2m-10,2m-1,1], width 4.          (1)

Every displayed digit is legal for m>=9. In the next first addition,
the outer opposite sum is 2m=b-1, while the inner opposite sum is
4m-11>=b. The low outer column produces carry zero, both inner
columns produce carry one, and the high outer column therefore has
sum b. The required first-sum width overflows. Thus map one is
defined and map two is undefined.

This proof uses literal finite digits, rather than a necessary-prefix
obstruction. It applies before any long return horizon is simulated.

## Complete symbolic coverage of the first six maps

The [checker](../scripts/verify_odd_valuation_three_six_map_kernel_filter.py)
uses the integer parameters

    m=8t+1, b=16t+3, T=2k+1,
    t>=1, 0<=k<=8t.                                  (2)

Every digit is represented as an affine form a*t+b*k+c. A cell is a
digit word together with a conjunction of nonnegative integer affine
forms. The two initial cells are exactly

    0<=k<=4t-1: [4k+3,4k+2,0],
    4t<=k<=8t: [4k-16t,4k-16t,1].                    (3)

They partition every allowed pair in (2) and represent K3(T) exactly.

For each addition column with total z and each possible outgoing
carry q=0,1, the successor digit is z-bq. The successor cell receives
both inequalities

    z-bq >= 0, b-1-(z-bq) >= 0.                       (4)

Both carries are tried. The first addition starts with carry zero;
a final carry one records failure at that map. Otherwise the second
addition starts with carry one, and its final carry is appended as
the new retained digit. Since legal digits and incoming carry bound
the sum by 2b-1, no possible carry lies outside {0,1}. All preceding
maps in a surviving cell were defined, so a recorded failure is a
first failure.

Each domain simplification preserves exactly its integer points.
For a nonconstant form a*t+b*k+c, put g=gcd(a,b). The integer
inequality is equivalent to

    (a/g)*t+(b/g)*k+floor(c/g) >= 0.                  (5)

This integer normalization is essential. Pure rational propagation
would retain many equality cells having no integer points.
Fourier-Motzkin elimination then projects the containing rational
domain onto t. An empty rational projection proves integer emptiness.
A nonempty projection is never treated as proof of an integer point.
To delete an inequality r>=0 as redundant, the checker first proves
that the other inequalities together with -r-1>=0 have empty rational
projection after (5). Since r is integer, this proves that no integer
point violates the deleted inequality.

Induction on the addition columns now proves coverage: every allowed
integer source follows its actual carry branch; (4) accepts that
branch; normalization, certified emptiness, and redundancy deletion
never remove the source; and every surviving integer point satisfies
all original digit and carry equations. The initial partition and
this induction establish completeness over unbounded t, rather than
over a sampled interval of bases.

The complete layer counts are:

| Attempted map | Surviving cells | Failure-containing cells |
| ---: | ---: | ---: |
| 1 | 9 | 0 |
| 2 | 27 | 1 |
| 3 | 159 | 0 |
| 4 | 667 | 0 |
| 5 | 4593 | 1 |
| 6 | 27115 | 32 |

Cells may have rational points but no integer points. They are not
counts of distinct kernels or trajectories. The complete failure
domains, affine source and first-sum digits, and layer hashes are
stored in the [report](../results/odd_valuation_three_six_map_kernel_filter.json).
Hashes record the computed layers; completeness follows from the
column induction and exact decisions above, not from hashes alone.

The second-map failure domain reduces exactly to

    k>=8t, k>=7t+1, k<=8t,

hence k=8t and t>=1, giving the universal case T=2m-1. The lone
fifth-map containing cell has t=3 and k=31/2, so contains no integer
pair. All 32 sixth-map failure domains have bounded exact projections
with t<=18. Enumerating their forced finite integer ranges gives
exactly the nineteen pairs in the table, without duplicates. This
proves both necessity and sufficiency of the classification.

## Interpretation for an arithmetic return sieve

Suppose, in addition, that the width-three return graph has a
necessary permutation rule

    3U+1 = a(3T+1) modulo m, a=4^(2L) modulo m,

with gcd(3,m)=1. Then any actual directed cycle must contain every
vertex in its entire arithmetic permutation orbit. Deleting any
one outgoing edge breaks that full orbit as a potential cycle.
The uniform killed vertex T=2m-1 therefore excludes its entire
arithmetic orbit from directed cycles, without simulating the other
vertices to the return horizon.

The transformed coordinate at this vertex is 3T+1=-2 modulo m,
a unit because m is odd. Its orbit consequently has exact length

    r=ord_m(a)=ord_m(4)/gcd(ord_m(4),2L).

Within this orbit, any actual path has at most r-1 consecutive edges.
No assertion is made about the other arithmetic orbits. If the
permutation is the identity, this argument excludes only the single
vertex; the six-map classification shows why such a short
undefinedness filter alone leaves a substantial obligation for large m.

This limitation concerns undefinedness through six maps. It does not
limit filters based on radial mismatch, longer exact trajectories,
the full-root center language, or other mathematical invariants.

## Reproduction and verification

Run:

```sh
python3 -B scripts/verify_odd_valuation_three_six_map_kernel_filter.py
```

The finite controls use complete integer additions and exact
retained-width reversal, without invoking the symbolic digit engine.
They exhaust every T for m=9,17,...,1025 and additionally check
selected endpoint and rational-boundary labels at six larger m,
including m=8*10^18+1. The report records their exact counts and all
finite-control failures.

The new files do not modify or replay historical producers or test
suites. This is a focused unbounded carry classification with separate
computational controls, not a proof-assistant formalization or an
ordinary Lychrel construction. Universal return-graph acyclicity and
auxiliary persistence beyond the stated filter remain open here.
