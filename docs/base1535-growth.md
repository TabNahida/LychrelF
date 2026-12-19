# Sharp three-map entry at every admissible width in base 1535

## 1. Result and scope

Let Q(c,n)=(v+R_n(v)+1,n+1), where v=c+R_n(c)<1535^n and R_n
reverses exactly n digits, including retained leading zeros. The stationary
root word S in base 1535 has L=360 radial pairs. For every finite source
of initial width n and every defined time, stationary depth k>=1 implies

    n >= 720+717*(k-1).                                  (1)

In particular, no source of width below 720 ever acquires S. For sources
of width at least 720, every first entry occurs within three maps, and
this upper bound is sharp at **every** such width.

The sharp family has a fixed vector U of 360 pair sums and a center
consisting of m zero digits, for any integer m>=0. The complete U is the
constant PAIRS in [the implementation](../lychrelf/base1535_growth.py) and
is also saved in the certificate's family.source_outer_pairs field.
Define a_i=min(U_i,1534), b_i=U_i-a_i, with digits written low to high:

    C_m = a_0 ... a_359 (0)^m b_359 ... b_0.             (2)

For every m>=0, all three Q maps exist and the S-prefix flags at times
zero through three are exactly false,false,false,true. Thus the initial
width is 720+m. The m=0 case is included, unlike the earlier base-767
family whose sharp delay requires one extra digit beyond its threshold.

Equation (1) also excludes all finite-center cycles of positive S-block
growth returns, including mixed block counts. It does not prove termination
of every Q orbit, give an infinite finite-seed trajectory, or construct an
ordinary Lychrel number. No literature novelty claim is made.

## 2. Discovery and the complete necessary basin

The [interval theorem](odd-interval-pulses.md) gives exactly three
intermediates in base 1535: its only critical site is class D at phase
349 of a 360-phase root cycle, and v2(1535+5)=2. A new complete
necessary double-preimage scout retained the length-one interval. This
showed why the two-map entry bound from bases equal to one modulo four
cannot simply be extended to every favorable odd base.

The producer then used the frozen complete language engine from
[critical odd growth](critical-odd-growth.md). Set A_0={S} and
A_(j+1)=Pre(A_j) minus {S}, allowing every terminal carry in Pre.
The exact counts are

| Language | Radial word count |
| --- | ---: |
| A_0 | 1 |
| A_1 | 5*2^357-1 |
| A_2 | 9*2^356 |
| A_3 | 2^361 |
| A_4 | 0 |

S belongs to Pre(A_0) and to none of Pre(A_1), Pre(A_2), Pre(A_3).
The union H of the four nonempty languages satisfies Pre(H)=H. Its
cardinality is 51*2^356, with 410 reachable canonical language nodes.
The saved basin, avoiding layers, and central boundaries together have
2,538 nodes. These are complete languages, not representative samples.

For actual sources already of width at least 720, all four relevant
prefixes have 360 pairs. A first-entry path longer than three maps
would give an A_4 word. A departure from S followed by a later return
would put S in Pre(A_j) for a positive j. Hence first entry has delay
at most three and S persists between any two of its occurrences.

## 3. The short boundary requires four exact temporal horizons

The exact width-719 preimage of the full width-720 radial language H
has 2^359 words; its exact width-718 preimage is empty. This already
excludes eventual S entry from all widths at most 718: an eventual
entry would cross these widths into H. The nonempty width-719 boundary
alone does not certify any future actual S entry.

If a width-719 source ever reaches S, its first successor has width
720 and then needs at most three further maps. Thus every possible
first entry is at one of times 1,2,3,4. Checking only the first three
horizons would leave the fourth case unresolved.

For each t in {1,2,3,4}, take every full radial word of width 719+t
beginning with S. Its remaining center is unrestricted: each extra
pair sum ranges over 0..3068 and each odd middle digit over 0..1534.
Pull this complete target language back through t exact finite Q maps,
using compatible central carries at every layer. All four source
languages are empty. The certificate saves the full target language,
each intermediate language and the final empty root for every horizon.

This proves that width 719 also never reaches S, so the all-time
threshold is 720. S itself attains this threshold at time zero, and
Section 4 supplies a source at that same width with first entry at time
three. The preliminary necessary threshold 719 was a weaker sufficient
bound; it was not an actual entry witness.

## 4. An exact finite-state proof for every zero-center length

A one-step forward carry state is q=(a,d,e,f,p). On source pair sum x,
choose inward bits A,D,E,F and compute

    u=x+a-1535A,   v=x+D-1535d,
    low=u+v+e-1535E,  high=u+v+F-1535f,
    output=low+p,  next=(A,D,E,F,high).                 (3)

All four computed digits must be in 0..1534. Compose three rows, so
one row's emitted pair is the next row's input. Start from all eight
stacks of the two exterior roots (0,0,1,0,0),(0,0,1,1,1).

Feed the fixed U while requiring each third-row output to equal the
corresponding symbol of S. Two flags record whether the first and second
output prefixes have already differed from S. The full 361-layer
relation ends in exactly eight stacks; both flags are true in all of
them. U itself differs from S. Consequently any exact central closure
of these stacks gives first entry precisely at time three.

Let B_0 be those eight stacks and let B_(j+1) contain every successor
obtained by feeding the zero pair through every stack in B_j. These
are complete sets; no choice of a preferred carry path is made.

| Zero pairs consumed j | Stack count | Empty center closes | Middle zero closes |
| ---: | ---: | --- | --- |
| 0 | 8 | yes | yes |
| 1 | 64 | yes | yes |
| 2 | 64 | yes | yes |
| 3 | 64 | yes | yes |
| 4 | 64 | yes | yes |

The certificate and independent reconstruction establish B_4=B_3 as
sets, not merely equal sizes. The transition rule is independent of j,
so all later sets equal B_3. Every even center length m=2j uses the
empty-center acceptance; every odd length m=2j+1 uses the middle-zero
acceptance. This proves (2) for every m>=0.

For one row, an empty center closes iff a=d and e=f and produces middle
digit p. A middle z closes iff u=2z+a-1535d and low=2u+e-1535f are digits;
it produces a final pair low+p. These newly created digits and pairs
must pass through all remaining rows. The producer propagates whole
central suffixes row by row; the checker recursively deletes the first
row and routes its new central pair through the remaining stack. Thus
acceptance means three compatible actual finite maps, not three
separately accepted prefix paths. Radial pair sums and the middle digit
determine both additions, so the fixed legal digit split in (2) realizes
these closures.

Literal integer trajectories for eleven selected lengths 0..8,16,31
provide implementation controls. Their finite range is not the proof
of the unbounded family; the exact subset fixed point is.

## 5. All-width depth induction

Widths below 720 have depth zero for every defined time by Section 3.
For n>=720 and a chosen occurrence of depth k>=1, let j be first S entry.
Then j<=3, and S persists until the chosen occurrence. The exact
stationary padding law strips this block and identifies the residual
trajectory with actual Q maps, of initial width

    n'=n+j-720 <= n-717 < n.

For k>=2 it ends with depth k-1, so strong induction on initial width
gives n-717>=720+717*(k-2). This is (1). For k=1 the base threshold
already suffices. No bound on the survival time of the small center is
needed. A repeatable positive-block growth cycle would make S-depth
arbitrarily large from one initial width, contradicting (1).

## 6. Verification and preservation

The independent checker takes the independently certified base-1535
stationary word from the frozen interval certificate as an explicit
premise. It rebuilds every basin and finite-horizon language with the
frozen independent sum/difference inverse columns and subtracted center
equations. The producer solves inverse columns using a different raw
formula. The all-width family is independently rebuilt with all Boolean
carry choices in (3) and recursive center flushing; literal controls
use digit-array addition instead of integer reversal.

Tests reject a missing fourth horizon, an incomplete target, a falsified
necessary boundary, an incorrect temporal delay, a changed unary stack,
an invalid repeat point, and unsupported existence or termination claims.
All 3,408 non-overview bindings of results/spatial_checkpoint_verification.json
are preserved. The predecessor SHA-256 is
7f795005548805b0668efddf4977f02bd1b93d4664380b85ca289382b26c67d1.

```sh
python3 scripts/certify_base1535_growth.py
python3 scripts/validate_base1535_growth.py
python3 -m unittest tests.test_base1535_growth -v
```
