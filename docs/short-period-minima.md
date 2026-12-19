# Least bases for one growing run at periods three through six

For a numeral in base b, let T add its canonical reversal. We require
every phase of a period to have fixed finite ends surrounding one
growing run of a constant digit. The digit and the ends can change
with the phase. After p maps the middle has grown by g digits and
the ends and digit have returned. We allow arbitrary finite widths,
arbitrary shifts of the middle length and eventual entry.

**The least bases for p=3,4,5,6 are 3921, 2076, 1634662, 4.**
All four minima are attained by families of ordinary Lychrel
integers. The exclusions also hold if palindromes are allowed.
[Periods one and two are impossible](one-run-period-three.md#2-why-three-is-the-least-possible-period)
over all integer bases.

| p | All bases checked through | All accepting bases in range |
| ---: | ---: | --- |
| 3 | 56,181,149 | 56 bases, starting at 3921. See [census](../results/period_three_census.json) |
| 4 | 5,000 | 2076, 2826 and 4826 |
| 5 | 2,000,000 | 1634662 and 1965246 |
| 6 | 200 | 4 and 197 |

These are minima of the bases at the specified periods. They are
independent of any order by seed size. For every accepting base in
this table the indicated period is also its first possible one
within this mechanism, as detailed below.

The subsequent [period-four census](period-four.md) covers all
bases through 100,001. The [lifted search](lifted-one-overflow.md)
extends the growth-one results at periods three and five through
one billion. The next [minimum at period seven](period-seven.md)
is 5,348,360,272.

## 1. Coverage

The [period-three search](one-run-period-three.md) is separate.
Here are the filters at periods four through six. Use n=b-1,
M=gcd(2^p-1,n) and phase-zero digit d. The [extreme-digit
exclusion](one-run-boundary-dynamics.md), [endpoint
potentials](universal-exterior-growth.md) and [digit-sum
obstruction](one-run-reverse-automaton.md) give

    b >= 4,   0 < d < n,   n divides (2^p-1)d,   M divides gd,
    p <= (1+floor(log2 b)) g,
    2g <= p for b>=5,     3g <= 2p for b=4.

For every surviving b,g, use all overflow strings of length p
and weight g up to rotation. The [producer](../scripts/certify_short_periods.py)
uses combinations anchored after an overflow. It compares the
strings read from right to left, retaining the largest representative.
A shorter fundamental period of the string causes no problem.
Every eligible d is tried in this orientation. Rotation preserves
eligibility since M is odd and the middle digit doubles modulo n.

The [reviewer](../scripts/verify_short_periods.py) uses all bit
strings and independently generates the bases and digits. At p=4,5
write d/n=j/m in reduced form. The possible m>1 divide 15 and 31
respectively. These numbers are squarefree and g is coprime to
them. The two divisibility tests are then equivalent to m^2
dividing n, given m divides 2^p-1. Indeed each prime dividing m
must also divide d. Conversely, any prime dividing M but absent
from m divides n/m automatically. At p=6 test all digits directly.

## 2. Two unrestricted-width searches

Use the [radial cut equations](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
At each depth we solve for a closed cycle of p opposite digit pairs.
The exterior has zero incoming low carries, high outgoing carries
equal to the overflow string and a leading one for each inserted
high digit. Every phase must have a positive leading digit. Keep
this root separate from later cuts. At the end require the stable
carries and delayed digits for the chosen middle. Every finite
pair of ends can be extended into the stable middle on both sides
until all phases reach such a common cut.

**[Sum search](../scripts/short_period_sums.cpp).** At an ordinary
phase store the low incoming and high outgoing carries c,h. Choose
the next two carries C,H. At an overflowing phase store c and the
offset z of the pending high digit from h. Choose C and the deferred
h. With q the current pair sum, the following phase has digits x,y.

    x = q+c-bC
    y = q+H-bh          ordinary
    y = z+h             overflow, with next offset q-bh

Track the current sum as q=A q_0+v with A positive. Intersect the
integer interval of possible q_0 with the digit restrictions on x,y,
including the first-layer constraint. Also require -1<=q-bh<=b-1
for the delayed offset. Replace q by x+y. At closure A=2^(p-g),
so there is at most one possibility, q_0=-v/(A-1). Test exact
divisibility and interval membership. All branches satisfying
these conditions generate the indicated cut, with future high
carry choices still deferred.

**[Digit search](../scripts/short_period_digits.cpp).** Keep all
carries and the true pending digits. The last phase overflows, so
the current high digit y_0 is known. Guess the inward high carry H
at every ordinary phase. Start with the unknown low digit x_0.
Modulo b, ordinary rows double the current sum then add c+H.
Overflowing rows add c and the stored high digit. After the
cycle the sum must again be x_0+y_0. This gives

    D x_0 = r mod b,       D=2^(p-g)-1,    0<=r<b.

Try every multiple r+jb for 0<=j<D, retaining all integer quotients
by D. This handles noncoprime b and D. Compute the low carries from
literal column additions, check the ordinary high carries and
leading digits, and require exact return of x_0. Finally enumerate
both high carry choices for each overflow, keeping every valid
buffer. This produces the full, uncompressed next cut.

The searches exhaust breadth-first queues with full keys. They
use 64-bit keys with size guards. For the stated ranges the sums,
offsets, products and shifts are within their integer types. The
[report](../results/short_periods.json) stores one row per schedule,
with b, string, sum vertices and edges, digit vertices and edges,
then first distances for eligible d in increasing order. Zero
means unreachable. All distances agree. Roots are included and
edges retain multiplicity.

| p | Schedules | Targets | Sum vertices | Digit vertices |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 2,196 | 6,246 | 34,781,769 | 138,948,453 |
| 5 | 6,243 | 187,290 | 19,949,215 | 79,151,079 |
| 6 | 319 | 1,038 | 537,493 | 4,205,445 |

## 3. Positive certificates

The [standalone arithmetic checks](../results/short_periods_audit.json)
supply each phase-zero seed as a list of most-significant-first
digits. Width w counts **pairs** to the first stable cut at that
alignment. Insert k copies of d at the midpoint.

| b | Schedule | d | w |
| ---: | --- | --- | ---: |
| 2076 | 0101 | 415, 1660 | 165 |
| 2826 | 0101 | 565, 2260 | 115 |
| 4826 | 0101 | 965, 3860 | 165 |
| 1634662 | 00001 | 1107351 | 136 |
| 1965246 | 00001 | 697345 | 57 |
| 4 | 001011 | 1 | 13 |
| 4 | 001011 | 2 | 18 |
| 197 | 010101 | 28, 56, 112 | 189 |
| 197 | 010101 | 84, 140, 168 | 198 |

A third search in Python recovers shortest paths for the positive
cases. It solves a congruence for q_0 directly, considering 0<=j<2D
since q_0 can exceed b. A separate check uses only the resulting
literal word, d, b and schedule. It adds integers for k=0 and 1,
checking that at every phase the longer word inserts one copy
of the current digit in exactly the same place. It checks the
required return to k=g and k=g+1 and a fixed opposite mismatch
outside the middle at every phase.

These two values suffice. With fixed ends, both the word and its
reversal are affine functions of b^k, by summation of the middle
geometric series. Hence the identities hold for **all k>=0**.
Positive leading digits and the observed mismatches are preserved.
This proves ordinary Lychrel existence independently of the negative
searches. Some listed digits differ only by time alignment. See the
[base-197 analysis](base197-one-run.md) for the whole route language.

## 4. Least periods in the accepting bases

The five examples at p=4,5 fail b=1 modulo 49, excluding period
three. Neither period-five base has 25 dividing b-1. Only 1634662
admits denominator three at period four. Growth two is excluded by
the [alternating obstruction](one-run-alternating-obstruction.md).
For growth one the sole pattern is 0001. The supplementary check in
the reviewer enumerates the eight carry bits at each cut, solves
7q_0=-v and finds exactly two edges. Both start at the root.

| q_0 | Three ordinary entries | Overflow entry |
| ---: | --- | --- |
| 233523 | (0,0) three times | (1,233522) |
| 233522 | (0,1) three times | (1,233521) |

Neither destination is the middle for 544887 or 1089774 and both
have no successor. This closes the only smaller-period case outside
the main table ranges. At b=4 and 197 the searches at p=3,4,5
already apply.

## 5. Reproduction

The first command builds the two C++20 programs and regenerates
the complete search. The second checks coverage and proves the
positive identities. The last command prints all four phases of
one example with two inserted middle digits.

```sh
python3 -B scripts/certify_short_periods.py
python3 -B scripts/verify_short_periods.py
python3 -B scripts/one_run_catalog.py 2076 -k 2 --phases
```

None of these bounds excludes other growing interiors or asserts a
minimum among general Lychrel seeds.
