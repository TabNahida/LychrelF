# Four two-parameter Lychrel families in base thirteen

**English** · [简体中文](base13-one-run.zh-CN.md) · [Topic index](topics.md)

Write $T$ for ordinary base-13 reverse-and-add, with A, B, C standing
for 10, 11, 12. Reversal drops leading zeros numerically. A word
already palindromic at step zero is excluded.

**Theorem.** The four families below obey

```math
T^{10}(N(\mathrm{branch},j,k))=N(\mathrm{branch},j,k+3)
\qquad(j,k\ge0).
```

All ten phases have unequal opposite digits within the first three
pairs. Thus every displayed integer is Lychrel. Varying the loop
count $j$ yields infinitely many pairwise disjoint forward orbits.

[Earlier base-13 families](bases.md#earlier-work) were already known.
This note focuses on the period-ten classification and the two parameters.

For the [one growing constant run](one-run-period-automaton.md)
mechanism, the minimum possible period in base 13 is exactly ten.
Up to time rotation, adding fixed bulk digits to both ends of the
middle, and shifting its length parameter, the four routes below
exhaust the period-ten returns. This classification concerns an
eventual word identity with fixed boundaries in each phase. It gives
no minimum over all Lychrel seeds or over other mechanisms.

## 1. Construction

A path from R to X or Y describes one word. Each edge has a left
word and a right word, both written most significant digit first.
Read the left words in path order, the middle, then the right words
in **reverse path order**, preserving the digits within each word.
At X the middle consists of k copies of 8. At Y use k copies of 4.

| Edge | Left | Right |
| --- | --- | --- |
| RO | 127A6 | 45A82 |
| OA | 52868 | 67692 |
| OC | 54C3A7C928036C3CA3A32B27198 | C79183A14A2AC40620939B7B2C5 |
| AB | 64C7A63232983C907C6B87A434CBA | 59B0425A79A5C809048814226A805 |
| BC | 578807B8B8A16468 | C76561B7A9C6C798 |
| CD | 05269A9A34903C5061452898012 | 731C8A72532704C3C844B8AA624 |
| DA | 7544C514142B68 | 676B1523060534 |
| BX | 486AA0C0027C1C48 | 894C1B7211BC9A69 |
| DY | 84622C0CCA50B084 | 4380B15ABB103263 |

| Branch | Vertex string | Width of each boundary |
| --- | --- | ---: |
| AX | ROA(BCDA)^j BX | 55+86j |
| AY | ROA(BCDA)^j BCDY | 98+86j |
| CX | ROC(DABC)^j DABX | 118+86j |
| CY | ROC(DABC)^j DY | 75+86j |

For instance AX with j=k=0 is the 110-digit word

    127A65286864C7A63232983C907C6B87A434CBA486AA0C0027C1C48894C1B7211BC9A6959B0425A79A5C809048814226A8056769245A82

The [constructor](../lychrelf/base13.py) needs no search.
The [certificate](../results/base13_one_run.json) gives both flanks
at every phase. The recorded XX and YY loops simply add one copy of
the current middle digit at each end of the middle.

## 2. Short arithmetic proof independent of the search

Use the same route at every phase i from 0 to 9, substituting the
phase-i words from the certificate. At every edge, the two lengths
are equal and independent of i. The middle digit alternates between
8 and 4, starting with the prescribed digit. Its length is k plus
the number of ones preceding i in 0010000101. At phase ten take
phase zero with k increased by three. These are canonical words.
The first mismatch depths from RO, starting at zero, are

    0,1,0,0,2,1,0,0,0,0.

Here is why six small parameter pairs per identity prove the full
result. Put X=13^(86j) and Y=13^k. In every phase, the left cycle
word is repeated j times and the right cycle word is repeated j
times. Each such block has value V(X-1)/(13^86-1), where V is the
fixed value of one copy, and place multiplier X. A middle with s
extra digits has value d(13^s Y-1)/12 and multiplier 13^s Y.
Concatenating two words multiplies the value of the first by the
place multiplier of the second and adds the value of the second.
Consequently the word value and its reversal are polynomials of
degree at most two in X and one in Y. This includes j=0 or k=0.
Leading zeros in a reversed block retain their place multiplier.

For each edge of time evolution, subtract the prescribed successor
from the sum of the word and its reversal. The 240 integer checks
in the [standalone verifier](../scripts/verify_base13_one_run.py)
give zero for all four branches, all ten steps and the grid
j in {0,1,2}, k in {0,1}. A polynomial of the given bidegree
vanishing on this grid vanishes identically, first in X at each
fixed Y and then in Y. The mismatch depths apply on the same
domain. Iteration therefore proves nonpalindromicity forever.

The overflow schedule 0010000101 has least period ten since its
weight three and length ten are coprime. An intersection of two
forward orbits synchronizes their future length increments. Hence
we can advance both to phase zero simultaneously. The phase-zero
route is uniquely readable from the opposite digits. At O the two
outgoing edges have different outer right digits, at B and D they
have different outer left digits. The remaining length determines k.
Consequently two such trajectories intersect exactly when their
branches, j values, and k residues modulo three agree.

A shorter certified example has 107 digits.

    15C63A13BC3400CC5949A54C9CBB1B7A6C4C0C8600860C839B2888892BA2800590C5900B50697C1ABCA0549A594C01042BC40A45B51

It was found by shortening the runs already present in the boundaries.
Sixteen literal additions, checking for a palindrome before each one,
reach AX with j=0 and k=2. This finite entrance argument uses only
nonnegative parameters for the infinite part.

An even shorter entrance has **101 digits**.

    60000000000000000000000000000004030000000000500000210CCCC33782B780CCBCC15BB3B72666C855341C59438151C2C

A bounded inverse search over pair sums found this word. The
[saved digits and integer](../results/odd_short_entries.json) and
[direct replay](../scripts/verify_odd_short_entries.py) make the
inverse search unnecessary for verification. Fifteen additions reach
the 107-digit word above. Thus the full entrance takes 31 steps,
all checked for nonpalindromicity. There is no minimality claim.

## 3. An exact smaller graph for arbitrary boundary widths

The remaining argument establishes completeness. It also explains
the [search implementation](../lychrelf/one_run_cuts.py) used for
[base 197](base197-one-run.md) and the [longer negative searches](one-run-frontiers.md).

Use any base b and prescribe a cyclic sequence of overflow bits
delta, rotating so its last bit is one. At a common radial depth
let q_i be the sum of the low and high digits at phase i. Let c_i
be the incoming low carry, h_i the outgoing high carry, C_i and H_i
the corresponding carries at the next inward cut. All carries are
bits. The low digit at phase i+1 is given by

    (C_i, x) = divmod(q_i+c_i, b).

When delta_i is zero, store (c_i,h_i). The next phase high digit
is y=q_i+H_i-b h_i. Try both H_i and retain (C_i,H_i) at the next cut.

When delta_i is one, the high output digit is delayed by one radial
layer because a leading one was inserted. Write y for the buffered
high digit used at the current depth of phase i+1. Store

    (c_i, z_i),      z_i = y-h_i.

Choose h_i at this layer, use y=z_i+h_i and store (C_i,q_i-b h_i)
at the next cut. Indeed that next buffer is q_i+H_i-b h_i. Its
offset from H_i is independent of H_i. Require every offset to
lie in [-1,b-1], and require the actual digits x,y to be in range.
A choice of H_i at an overflowing phase has no other use at this
layer, so it can be postponed without mixing incompatible histories.
The entry has at most 2(b+1) possibilities in place of 4b.

At the first layer take c_i=0, h_i=delta_i, y=1 at overflows and
require every high digit positive. In either case q_(i+1)=x+y.
Try every initial q_0 (1 through b at the first layer since the
last phase overflows, otherwise 0 through 2b-2). Require closure
after one time cycle. The last emitted pair supplies the initial
digits. No split of q_0 is needed in advance.

For middle digit d_i with stable carry e_i, the terminal entries are

    (e_i,e_i)                  if delta_i=0,
    (e_i,2d_i-b e_i)           if delta_i=1.

The second expression equals (e_i,d_(i+1)-e_i) in component notation.
Thus one can choose the deferred carries to be e_i and fill the
middle at any length. Even length zero joins equal carries. Conversely
any actual eventual one-run cycle can extend all fixed boundaries
to a common radial width deep in the stable middle. Reading its
columns produces an accepting path. Thus reachability decides the
unmarked identities. Nonpalindromicity needs a separate check, supplied
here by RO for every route.

## 4. Exhaustion and independent comparison

The [extreme-digit obstruction](one-run-boundary-dynamics.md) leaves
only nonextreme cycles under doubling modulo 12, namely 4 and 8.
The period p is even. Since 3 divides 2^p-1 and neither digit is a
multiple of three, the [digit-sum condition](one-run-reverse-automaton.md)
requires 3 to divide growth g. The [endpoint bound](universal-exterior-growth.md)
gives g at most p/2. For p at most ten, only p=6,8,10 and g=3 remain.

The [C++ traversal](../scripts/one_run_graph.cpp) regenerates the
graphs and all useful digit labels. The three periods have 4, 7 and
12 overflow necklaces. Both digit
alignments were checked in every case. Exactly 0010000101 admits
a terminal cut. Its graph has 38,882 vertices and 39,461 labelled
edges including the separate root. Keeping only paths to either
terminal leaves 154 vertices and 157 edges. Contracting vertices
with a single incoming and a single outgoing edge, keeping the
root and terminals, gives precisely the table in Section 1 and
two padding loops. All finite paths to first acceptance consist
of one entry, full turns around ABCDA, and one exit. This also
proves minimality of 55 pairs for a common terminal cut in this
alignment. It does not require 110 digits in every predecessor.

The [independent audit](../results/base13_one_run_audit.json) uses
the older uncompressed low-digit and high-carry recursion. The
successful graph has 250,302 vertices, 254,201 edges and 157 useful
vertices. To compare the two useful languages, expand the contracted
table and follow pairs of vertex subsets from the two roots. At every
pair, compare the sets of accepted middle digits and available labels
(all ten opposite digit pairs). For each label advance to the full
sets of destinations. The queue closes after 154 subset pairs.
Induction on the label string proves equality for every finite path,
including arbitrary repeated turns. The independent proof of the
positive families in Section 2 uses no graph counts.

## 5. Reproduction

From the repository root, run the first command for the short integer
proof alone. The other commands regenerate the proof data and perform
the full independent audit.

```sh
python3 -B scripts/verify_base13_one_run.py
python3 -B scripts/verify_odd_short_entries.py
python3 -B scripts/certify_base13_one_run.py
python3 -B scripts/verify_base13_one_run.py --audit
```

See also the [counting lower bounds](odd-one-run-counts.md).
All claims concern the stated base. No literature priority is asserted.
