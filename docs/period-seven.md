# The least base at period seven

**The least integer base for a one-constant-run return of period
seven is 5,348,360,272.** It occurs with growth one. All other
bases through that value are excluded at every growth and every
finite width. The exhibited path gives ordinary Lychrel integers,
with a proof for each nonnegative initial middle length. The
result concerns the prescribed shape of the boundary cycle.

## 1. Positive result and the other periods at this base

Take the [single-overflow witness](../results/lifted_one_overflow.json)
with base b=5,348,360,272. Its phase-zero seed has 2,355 pairs.
Insert k copies of 421,130,730 between the two halves. Seven
reverse-and-add steps return exactly the same boundaries with
k+1 middle digits. The first differing opposite digits in the
seven phases are at depths 0,1,0,0,0,0,1, counting from zero.
The [integer checks](lifted-one-overflow.md#independent-audit)
prove this identity for all k>=0. The [short form](one-overflow-ends.md)
starts at phase one, absorbs two middle copies, and uses the
digit 842,261,460. Its seed has 4,708 digits.

```sh
python3 -B scripts/one_run_catalog.py 5348360272 --short
```

At this base put n=b-1. For p=1,...,6 the gcd of n and 2^p-1
takes the values 1,3,1,3,1,3. Also n=3 modulo 9. Thus at shorter
periods the only possible interior digits are n/3,2n/3, neither
divisible by three. Digit sum requires growth divisible by three.
Only period six at growth three remains. The [alternating
obstruction](one-run-alternating-obstruction.md) excludes it.
Seven is therefore the minimum period in this base as well.

## 2. All possibilities at period seven

The middle denominator divides 127 and is nontrivial, so it is
127. The [endpoint bounds](universal-exterior-growth.md) give
1<=g<=3. Since 127 divides gd and is prime, the starting
middle digit d is divisible by 127. Consequently

    b = 16129 k+1,      d = 127 k J,
    1<=k<=331599,       1<=J<=126

through the base in the theorem. The [lifted search](lifted-one-overflow.md)
covers all growth-one choices. The other growths require only three
temporal schedules.

Indeed, two successive length increases force a visit to exterior
pair sum one within at most three increases. After the first
increase the sum is at most b. For a second it has to be b-1 or b.
The former forces the next sum b, the latter gives one. But from
one, during the next seven steps the sum is too small for any
overflow. After i ordinary steps it is at most 2^(i+1)-1, whereas
b-1>=16129. This contradicts temporal closure. Up to rotation,
binary strings of length seven with no adjacent cyclic ones
and weight two or three are

    0000101,   0001001,   0010101.

Each string ends in a one, so phase zero follows an overflow. All
126 starting digits are tested for every string and k.

## 3. Two exact searches on each side

Use the [deferred column equations](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
Each program alternates batches of work from the exterior and
from the set of all stable cuts. It is sufficient for either
reachable set to be exhausted. On the inward side test for every
stable cut. On the outward side test for every valid first layer
from the separate exterior root. A successful encounter aborts
the exclusion. The outer test requires zero incoming low carries,
ordinary outgoing high carries zero, overflow outgoing high carries
one, a buffered one in those positions and positive high digits.

**Inwards.** The [producer](../scripts/period_seven_layers.cpp)
keeps the current sum affine in the first pair sum. For each
choice of carries, intersect the allowed first-sum interval with
both digit inequalities, then close the time cycle. The coefficient
of the first sum in the closure equation is 2^(7-g)-1.

The [auditor](../scripts/audit_period_seven.cpp) separates layers
with unequal low and high output carries. A mismatch forces the
sum n, so one may start at each such position with this known
sum and replay seven rows. Otherwise ordinary outputs are the
known high carries. Choose the common output bits at overflows.
The remaining unknown ordinary high inputs form a binary integer
H from zero through D=2^(7-g)-1. The closure equation has form
D q_0+H=constant, leaving at most two possibilities. Test all
columns directly. These two branches cover every layer, including
neutral sums on which output carries happen to agree.

**Outwards.** A group is a sequence of ordinary rows ending in
one overflow. At the inner cut of an overflow write C,Z for
the low carry and offset. Choose exterior high bit f. Its input
sum is Z+bf and the low output digit is x+c where x=Z+b(f-C)
and c is the unknown exterior low bit. Recover the preceding
ordinary sums in the group. This leaves a known group start sum.

For the next group's start sum s, the buffered high digit of
this overflow must be s-x-c, hence the new offset is s-x-c-f.
Consequently the sum of offset and carry is s-x-f, independent
of c. For each overflow store this sum and the subset of bits c
for which both digits are valid. These choices are independent
over groups **for this tuple of group solutions**. Store a separate
record for each resulting Cartesian product. No coordinatewise
union of unrelated products is performed. Expanding all bit choices
in any one product therefore gives precisely a set of genuine
predecessors. Canonical exterior acceptance is checked before
discarding duplicates.

The producer undoes the ordinary additions separately, by trying
each exterior high bit and recovering the low bit by parity.
The auditor instead solves a packed block equation. If L=2^r
for r ordinary steps, t,h are the inner ordinary low and high
bits packed earliest first, u,v the outer ones, S the input
sum at the overflow, then

    L s + u = S+b(t+v)-h.

Given v, division determines s,u. Every output digit is then
recomputed. One shortcut applies only if S differs from n and
lies strictly between L and 2n-L. Then v=t. Otherwise try every
v. To see the shortcut, an unequal output makes the next sum n.
It either stays neutral or leaves for 0 or 2n. After i more
steps the distance from that extreme is at most 2(2^i-1),
below L for the remaining rows. All block lengths here are
at most four. This argument uses the large lower bound on n.

## 4. Coverage and large graphs

| Schedule | Producer inward | Producer outward | Audit inward | Audit outward |
| --- | ---: | ---: | ---: | ---: |
| 0000101 | 172,578,562 | 487,167,920 | 216,011,048 | 417,359,910 |
| 0001001 | 112,392,897 | 309,290,614 | 133,118,839 | 253,042,888 |
| 0010101 | 263,797,886 | 769,923,784 | 320,562,123 | 630,935,048 |

These counts include both directions, even when the other
direction provided the conclusive exhaustion. Five parameters
needed the [layer-by-layer driver](../scripts/period_seven_bounded.cpp).
They are k=41709,92604,126014 for 0000101 and 6805,73540 for
0010101. Each program was restarted at depth zero on these cases.
Within a layer use exact equality, retaining a bounded cache across
layers. The cache compares the entire key, treats zero separately
and may only cause extra work on eviction. An empty frontier still
certifies exhaustion. The driver checks every forward layer for
terminals, including the first, and keeps the two distinct
implementations of the column equations. Neither search adopts
a cutoff in width.

The [saved report](../results/period_seven.json) covers all 994,797
base-schedule combinations or 125,344,422 alignments. The producer
finished by outward exhaustion in 4,919 cases, the auditor in 4,341.
In the others they exhausted the inward queue. The
[coverage checker](../scripts/certify_period_seven.py) re-enumerates
necklaces, checks the ranges without gaps and binds both programs,
the additional driver and the single-overflow report. Each block
lists the schedule, inclusive bounds, special-driver flag, then
counts for each method in order of inward expansions, outward
expansions and cases completed by the outward queue. The standard
producer also records the peak number of nonroot inward expansions
for one case and a corresponding k.

The [transition comparison](../tests/check_period_seven_layers.cpp)
compares decoded one-layer sets, including small-base neutral
controls. It covers 130,066 inward and 53,056 outward cuts.
Only the full computation supplies an exhaustive negative result.

```sh
python3 -B scripts/certify_period_seven.py --check
g++ -O3 -std=c++20 tests/check_period_seven_layers.cpp -o /tmp/check-seven
/tmp/check-seven
python3 -B scripts/certify_period_seven.py --threads 4
```

The last command regenerates the multi-overflow report. It can take
substantial CPU time and several gigabytes of memory. The first
command checks the stored records without repeating those searches.
No failed or resource-limited run is counted.
