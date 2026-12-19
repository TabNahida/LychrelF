# All period-four bases through 100,001

Exactly **30 integer bases** through 100,001 admit a fixed-boundary
return of period four around one growing constant run. The minimum
is 2,076, the minimum odd base is **49,201**, and the minimum odd
base at growth two is **59,201**. Each accepted base yields ordinary
Lychrel integers. These minima concern this form of return. The
negative cases are proved without any restriction on the widths.

The [complete census](../results/period_four_census.json) records
every distance, the phase-zero digits of the shortest representatives
and the first fixed mismatch at each phase. Generate a word by
inserting k copies of the indicated digit at the midpoint of its
seed. Four maps return the same ends and insert g further copies.

| Growth | Smallest base | All accepting bases in this range |
| ---: | ---: | --- |
| 1 | 11176 | 11176, 41576, 49201, 73999, 94951 |
| 2 | 2076 | 2076, 2826, 4826, 25826, 26076, 33326, 34076, 42326, 44426, 44826, 55076, 56076, 59201, 59576, 61326, 64076, 65201, 70326, 73326, 76501, 77326, 80076, 84576, 94076, 99326 |

For growth two a time rotation by two preserves the schedule.
With this freedom the initial middle digit in all examples except
76501 is (b-1)/5. In 76501 it is 11(b-1)/15. Base 44426 shows
why dropping the [unequal-carry correction](one-run-transport.md#4-two-necessary-nonzero-corrections)
would wrongly exclude a genuine return.

## 1. Coverage

Use [the general short-period filters](short-period-minima.md).
Put n=b-1. At period four the middle denominator m divides 15
and is nontrivial. Endpoint and digit-sum tests require 1<=g<=2
and m^2 dividing n. Indeed, if d/n=j/m in lowest terms,
m divides gcd(n,15) and hence gd. As g and j are units modulo m,
this requires m to divide n/m. Conversely m^2 dividing n ensures
the digit-sum test for this m because 15 is squarefree. In
particular every candidate has b>=10.

At growth one the only schedule is 0001 up to rotation. All
fractions with m=3,5,15 must be tested. At growth two the
[endpoint equality argument](one-run-alternating-obstruction.md#1-equality-requires-alternating-overflows)
forces schedule 0101. The rest of that theorem excludes m=3.
For m=5 take j=1,2 and for m=15 take j=1,2,7,11. The remaining
fractions result from the two-step rotation j -> 4j modulo m.
It is essential to keep both 7 and 11 for m=15.

## 2. The two independent searches

At growth one the [single-overflow engines](one-overflow-census.md)
give all 41,774 distances in 14,667 bases, with 2,161,103 forward
vertices and 6,572,528 reverse vertices. At growth two there are
9,776 representatives in 4,000 bases. The [product search](../scripts/period_four_pairs.cpp)
visits 144,953,933 records and the [individual-cut audit](../scripts/audit_period_four_pairs.cpp)
visits 579,721,791 records. Both obtain identical shortest
distances in every case. Exhaustion is required whenever the
exterior is not reached. An abort gives no decision.

Here is the calculation for growth two. Split a layer into two
groups each consisting of one ordinary and one overflowing step.
Use [deferred cuts](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
Within a group let t,h be the inner low and high ordinary carries
and C,Z the inner low overflow carry and offset. Choose the outer
high overflow bit f. Then the input sum of the overflowing step
is s=Z+bf. Its low output digit is x+c with x=s-bC and as yet
unknown incoming bit c.

For the ordinary row try an outer high carry r. Its outer low
carry l and its input sum q are given by

    2q+l = s+b(t+r)-h.

Take the quotient and remainder and check that q+l-bt and q+h-br
are digits. For the two groups jointly, let Q be the input sum
of the following group. The buffered high digit coming from the
overflow is Q-x-c and the new outer offset is Q-x-c-f.
Thus the new sum of offset and low carry is Q-x-f, independent
of c. Store that value and the set of c for which both digits
are in range. The pair of such sets represents an exact Cartesian
product because the two group solutions have already been fixed.
Keep different products separate. To reach the exterior require
zero low and ordinary outer high bits, both f=1, both buffered
digits one and positive ordinary high output digits.

The auditor tries l and r explicitly, recovers the two ordinary
output digits from their sum s and difference l-h+b(r-t), and
checks the recovered input sum. It tries the four choices of the
two incoming overflow bits and stores each resulting cut separately.
Both searches use breadth first traversal. A parent index and the
last group's two selected bits suffice to recover each phase-zero
pair in the product search. Direct integer sums check the returned
words at two successive lengths and the fixed mismatches. The
affine geometric-series argument then proves the identities for
all k>=0.

## 3. Reproduction

The [runner](../scripts/certify_period_four.py) checks that the
candidate keys and distances agree. Under `single` each row is
the base, forward vertex and edge counts, reverse vertex and edge
counts, then the distances in order of increasing middle digit.
Under `paired` each row contains base, middle digit, distance,
number of product records and number of individual records.
A zero distance means unreachable. Separate `witnesses` supply
the actual proofs. All numbers in digit lists use decimal notation.

```sh
python3 -B scripts/one_run_catalog.py 49201 --short
python3 -B scripts/one_run_catalog.py 44426 -k 2
python3 -B scripts/certify_period_four.py --threads 4
```
