# The least base at one digit of growth, with arbitrary period

**The least integer base is 3921** for a fixed-boundary return
around one growing constant run which gains exactly one digit per
period. The period itself can be any positive integer. The complete
list of such bases through **8192** is

| Base | Period | Phase-zero digit | Least common cut | Shortened length |
| ---: | ---: | ---: | ---: | ---: |
| 3921 | 3 | 2800 | 16 | 30 |
| 4501 | 8 | 3000 | 9 | 16 |
| 6022 | 6 | 2007 | 139 | 276 |

There are no other periods or phase-zero digits at this growth in
this base range. Each row gives ordinary Lychrel integers. Phase
zero is immediately after the sole overflow. The shortened length
is that of the shortest literal formula at phase one, by the
[exact end-length theorem](one-overflow-ends.md). No bound on the
sizes of earlier predecessors is implied. At other growth rates
there are examples in [smaller bases](short-period-minima.md).

The [census](../results/one_overflow_census.json) additionally
covers all periods through eleven in every base through 65,536.
It has 34,371 base-period pairs, 128,554 middle alignments and
12 positive alignments. All have [integer witnesses](../results/one_overflow_audit.json).
For the distribution at a fixed period beyond these ranges see
the [zero-density theorem](one-overflow-density.md).

## 1. A standalone 16-digit example

Use these digits in base 4501 and insert k copies of 1500 between
the lines.

    35 3934 1457 3456 2966 1476 2942 1535
    1535 2942 1475 2965 3457 1457 3933 35

The resulting W(k) satisfies T^8 W(k)=W(k+1) for every k>=0.
Here is a proof using only integer addition. In each of the eight
phases compare k=1 and 2. Inserting one more copy of the phase
digit at a fixed cut converts the first word to the second.
For every k>=1 the suggested word and its reversal are affine
in 4501^k by the geometric-series formula. Thus two integer
checks per step prove all the identities. Opposite mismatches
within the outer four pairs are fixed. The initial case k=0 is
checked separately.

```python
b = 4501

def W(k):
    return ([35,3934,1457,3456,2966,1476,2942,1535]+[1500]*k+
            [1535,2942,1475,2965,3457,1457,3933,35])

def T(word):
    total = 0
    for a, z in zip(word, reversed(word)):
        total = b*total+a+z
    out = []
    while total:
        total, digit = divmod(total, b)
        out.append(digit)
    return out[::-1]

a, z = W(1), W(2)
for i in range(8):
    w = 9 if i == 7 else 8
    assert len(a) == 17+(i == 7)
    assert a[0] and a[:4] != a[::-1][:4]
    assert z == a[:w]+[1500*2**(i%2)]+a[w:]
    a, z = T(a), T(z)
assert a == W(2) and z == W(3)
a = W(0)
for _ in range(8):
    assert a != a[::-1]
    a = T(a)
assert a == W(1)
```

The period eight here is also the least period of any one-run
return in base 4501, allowing other growth rates. Through period
seven the [short-period results](short-period-minima.md) cover
p<=4. At p=5 and 7 the middle denominator would divide both
4500 and 31 or 127, impossible. At p=6 the gcd is 9. The middle
digit must be a multiple of 500, and 9 must divide gd with
1<=g<=3. Only g=3 with d=1500 or 3000 survives. The
[alternating obstruction](one-run-alternating-obstruction.md)
excludes this equality case.

## 2. Why unbounded periods reduce to a finite search

Let n=b-1, L=2^(p-1), D=L-1. The [endpoint bound](universal-exterior-growth.md)
requires b>=L for total growth one. At equality n is coprime
to 2^p-1 so no nonextreme middle is possible. Consequently n>=L.
Periods one and two and the extreme middles are already
[excluded](one-run-period-three.md#2-why-three-is-the-least-possible-period).
The remaining necessary tests are

    M=gcd(2^p-1,n),    0<d<n,    n divides (2^p-1)d,    M divides d.

The [producer](../scripts/certify_one_overflow.py) takes positive
multiples below n of lcm(n/M,M). The [reviewer](../scripts/verify_one_overflow.py)
uses reduced fractions a/m instead. Here m>1 divides 2^p-1,
m^2 divides n and M divides a(n/m). These conditions are equivalent
because m divides M and a is coprime to m. Every possible m is
less than 256 for b<=65536. At one overflow the only schedule up
to rotation ends in 1 with all prior bits zero. Both enumerations
test every alignment.

## 3. Computing a forward layer with few carry trials

Use the [deferred cuts](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
The [forward engine](../scripts/one_overflow_forward.cpp) packs
the ordinary low and high carry bits into integers a,h in [0,L)
at the outside cut and A,H at the inside cut, earliest bit most
significant. Write c,z and C,Z for the respective overflow bit
and offset. No assumption about nonneutral sums is made.

**Neutral interval lemma.** The positions where A and h differ
are empty or one interval on which a differs from h everywhere.

Indeed differing output carries require input sum n and produce
digits 0 and n. Then A at that position is the old low bit a
and the next sum is n again. On leaving such a string, equal
output carries with input sum n give either two zeros or two
copies of n. Once an extreme sum 0 or 2n has been produced, its
distance from that same extreme is at most 2(2^t-1) after t more
ordinary steps, as long as this is below n. This follows from
doubling and adding at most two to the distance. There are at most
p-2 such steps left and 2(2^(p-2)-1)<L<=n. Another neutral row
is impossible. This proves the lemma.

Try A=h and every contiguous flip within a string of differing
bits of a and h. At overflow try the exterior high carry f and
interior low carry C. Phase zero has high digit y_0=z+f.
Write q for the overflow input sum and s=q-bC. Then x_0=s+c,
Z=q-bf and q_0=s+c+y_0. The ordinary recursions sum to

    q = L q_0 + a + H - b(A+h).

Thus

    D s + H = b(A+h+C) - a - L(c+y_0).

With 0<=H<=D this leaves at most two integer choices for s.
Check every digit and carry, the range of Z and the exact return
to q. At the exterior set a=h=c=z=0 and f=1, requiring positive
high digits. The graph is explored by breadth first search with
complete keys and a separate exterior root.

## 4. Independent reverse search and positive checks

The [other engine](../scripts/one_overflow_reverse.cpp) starts at
each stable middle. Try both f, giving q=Z+bf, then recover
ordinary rows from last to first. For a known next sum t, inner
low and high bits C,H, guess the outer high bit h. The least
significant bit of t+b(C+h)-H is the outside low bit c and the
quotient by two is the previous pair sum. Check both output
digits explicitly. At the end try the low bit of the overflow.
The low phase-zero digit and q_0 determine its high digit and
therefore the previous offset. Check the exterior constraints
before discarding duplicate states. This inversion does not use
the neutral interval lemma. Both searches exhaust their queues.
A resource exception prevents writing a result for an incomplete run.

First distances agree for every target. The forward columns below
include a separate root for each base and period. Reverse counts
sum separate traversals for the different middle alignments.

| Scope | Base-period pairs | Alignments | Forward vertices | Reverse vertices |
| --- | ---: | ---: | ---: | ---: |
| All periods, b<=8192 | 4,756 | 18,700 | 2,043,880 | 54,952,604 |
| Including p<=11, b<=65536 | 34,371 | 128,554 | 30,399,686 | 134,584,850 |

The stored rows give the base and period followed by forward
vertices and edges, reverse vertices and edges, then the distances
in increasing order of allowed d. Zero means unreachable.
Python independently solves a congruence for the first pair sum
to recover a shortest witness for each accepting digit. Direct
integer additions check the phase words at middle lengths zero
and one and their outer mismatches. The short form is also checked
at lengths zero, one and two.

```sh
python3 -B scripts/certify_one_overflow.py
python3 -B scripts/verify_one_overflow.py
```
