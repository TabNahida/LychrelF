# Period three is attainable and optimal over all bases

For ordinary reverse-and-add in base b, write T for adding the
reversed canonical numeral. A palindrome at time zero counts as a
palindrome. Consider eventual returns with fixed finite ends around
one growing run of one digit, possibly a different digit in each
phase. The following results concern this precise mechanism.

* The least possible period over **all integer bases** is three.
  The least base admitting period three is **3921**.
* At period three the least common stable cut width is **10 pairs**,
  attained only in base **9213**. The minimum starting length for
  a literal formula with an empty middle is **18 digits**.
* Exactly **56 bases through 56,181,149** admit a period-three return.
  Each gives ordinary Lychrel integers. The searches in that range
  have no bound on the width of either end.
* Counting distinct forward orbits of these normalized returns by
  common cut width gives finite total counts in 32 bases, polynomial
  cumulative growth in seven and exponential growth in seventeen.

The [census](../results/period_three_census.json), [all useful
graphs](../results/period_three_languages.json) and [independent
checks](../results/period_three_audit.json) use digits written in
decimal. The base of the arithmetic is always specified separately.

The [larger census](lifted-one-overflow.md) extends the count to
148 bases through one billion. The [larger classification](lifted-languages.md)
checks the same 56 languages in the overlap. The counts in this
note refer to the earlier interval.

## 1. An 18-digit example and an elementary proof

In base 9213 take this sequence of digits, most significant first.

    3071 2048 340 8758 3677 1239 1418 7320 5593
    5593 7321 1419 1239 3676 8758 341 2047 3070

Insert k copies of the digit 7896 at the line break to obtain N(k).
For every k>=0, **T^3 N(k) = N(k+1)**. All terms avoid palindromes.
Here is a standalone proof with no graph or repository dependencies.
The steps use exact integer addition, with no limit on subsequent
iteration.

```python
b = 9213

def T(a):
    n = 0
    for x, y in zip(a, reversed(a)):
        n = b*n+x+y
    out = []
    while n:
        n, r = divmod(n, b)
        out.append(r)
    return out[::-1]

def N(k):
    return ([3071,2048,340,8758,3677,1239,1418,7320,5593]+[7896]*k+
            [5593,7321,1419,1239,3676,8758,341,2047,3070])

def M(k):
    return ([6141,4095,682,8303,7353,2478,2838,5429,1974]+[6580]*k+
            [1974,5428,2837,2478,7354,8303,681,4095,6141])

def P(k):
    return ([1,3069,8190,1364,7394,5494,4956,5676,1644,3949]+[3948]*k+
            [3947,3949,1644,5675,4957,5495,7393,1363,8191,3069])

for k in (1, 2):
    assert T(N(k)) == M(k)
    assert T(M(k)) == P(k-1)
    assert T(P(k-1)) == N(k+1)
    for a in (N(k), M(k), P(k-1)):
        assert a[:3] != a[::-1][:3]

a = N(0)
for _ in range(3):
    assert a != a[::-1]
    a = T(a)
assert a == N(1)
```

Each of N(k), M(k), P(k-1) and their fixed-width reversals is affine
in b^k for k>=1. This follows by summing the geometric series for
the repeated digit and keeping its place multiplier. The two checked
k values therefore prove each identity for all k>=1. The first three
pairs are independent of k. The remaining starting case k=0 is
checked separately. Iterating gives the stated result.

In the census P is phase zero, the first phase after a length increase.
Both sides of P have ten fixed digits. At phases one and two the
innermost fixed pair can be absorbed into the run, giving N and M
with nine fixed digits per side. This explains why an 18-digit
example coexists with the minimum of ten pairs at a **common**
cut. The [exact end-length theorem](one-overflow-ends.md) proves
that these are the only two minimum-length literal formulas.
It leaves earlier predecessors and other mechanisms open.

## 2. Why three is the least possible period

The [extreme-digit obstruction](one-run-boundary-dynamics.md)
eliminates zero and b-1. Any recurrent middle digit d obeys
(2^p-1)d=0 modulo b-1, with 0<d<b-1. Thus p=1 is impossible.
For p=2 necessarily b=3a+1, the digits are a and 2a, and g=1
by the [endpoint bound](universal-exterior-growth.md). The
[digit-sum obstruction](one-run-reverse-automaton.md) requires
3 to divide d and hence a. This puts us in the range a>=3 of the
[alternating obstruction](one-run-alternating-obstruction.md),
which rules out 2g=p. This proves the lower bound for all bases.

At p=3 the reduced middle denominator is seven, b>=8 and g=1.
The schedule up to time rotation is 001. For d=j(b-1)/7 with
1<=j<=6 the digit-sum condition is 7 dividing d. Consequently
**b=49k+1** for some positive k. Every initial j is checked.
A time rotation may change j, which is why testing all six matters.

For period three and a common cut of width w the [general base
bound](one-run-base-bound.md) gives D=3, R=4 and m=7, hence

    b <= 56·4^w - 43·3^w.

The right side increases with w. Through w=10 its largest value is
56,181,149. This leaves exactly 1,146,554 positive k. The complete
unrestricted-width sweep of those bases finds just one initial
digit with first acceptance at width at most ten, namely 3948 in
base 9213, at width ten. It also gives width sixteen in base 3921
and no acceptance below that base. The remaining bases above the
range cannot change either minimum. Independently of the finite
range, the [one-overflow density theorem](one-overflow-density.md)
shows that the proportion of bases accepting period three tends
to zero.

## 3. Two complete searches

Write x_i,y_i for low and high digits, q_i=x_i+y_i. In each phase
c_i,h_i are the low incoming and high outgoing carries, and C_i,H_i
the corresponding carries at the next layer. See the [cut equations](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths)
for the exterior, middle and deferred digit convention. At the
exterior require all three leading digits positive. The root is
kept separate from all interior vertices.

The [sum implementation](../scripts/period_three_sums.cpp) stores
(c_0,h_0,c_1,h_1,c_2,z), where z=y_0-h_2 is the deferred offset.
Try all choices of the three C bits, H_0,H_1 and h_2, taking h_2=1
at the exterior. With

    u=c_0+H_0-b(C_0+h_0),  v=c_1+H_1-b(C_1+h_1),
    t=c_2+z+h_2-b C_2,

the successive sums are q_1=2q_0+u, q_2=2q_1+v, q_0=q_2+t.
Thus 3q_0=-(2u+v+t). Check divisibility, compute all six digits,
and check their ranges and the new offset q_2-b h_2. Every valid
edge occurs. The stable carry bits for j are exactly its three
binary digits, including leading zeros.

The [digit implementation](../scripts/period_three_digits.cpp)
stores all six carries and the actual y_0. Try the two ordinary
high carry choices H_0,H_1. The equation for returning to the
starting low digit is

    3x_0 = -4y_0-2(c_0+H_0)-c_1-H_1-c_2    modulo b.

Take the least nonnegative residue and add 0, b or 2b to get
all candidates for 3x_0 in [0,3b). This also covers bases divisible
by three. Try H_2 and perform all six ordinary column additions,
checking the prescribed high carries and the return to x_0.
Here the low carries are computed directly.

Both breadth-first searches exhaust their queues, retaining complete
keys and testing the six stable targets. Every shortest distance agrees,
including all unreachable cases. The following counts include one
root per base and count edges with multiplicities.

| Form | Vertices | Edges |
| --- | ---: | ---: |
| Sum and deferred carry | 682,874,563 | 683,120,884 |
| Digits and explicit carries | 1,364,602,512 | 1,366,241,708 |

The compact census stores every positive result, exact block totals,
and hashes of both streams of per-base distances and sizes. The
reproduction command regenerates both streams and compares every
row before constructing the report. Digests are for reproducibility.

## 4. From useful paths to actual orbits

The useful graphs contain 22,003 vertices and 22,224 edges in all.
Each row in `arcs` is [source, destination, x_0,x_1,x_2,y_0,y_1,y_2].
Read any finite path from vertex zero to an accepting vertex. At
phase i write its y digits in path order, then k copies of the
current middle digit, then its x digits in reverse path order.
The field `ends` supplies the phase-zero middle digit. Double it
modulo b-1 at each step. The schedule 001 preserves k twice and
increases k by one on return.

The [independent verifier](../scripts/verify_period_three.py)
recovers a single carry cut at each vertex and checks every edge
and terminal. For each phase separately it traverses only edges
whose opposite digits match. None of these three restrictions can
reach a terminal in any of the 56 graphs. Thus **every** accepting
path gives an ordinary Lychrel family. The optional audit reconstructs
the uncompressed useful graphs and follows pairs consisting of a
saved vertex and a set of uncompressed vertices. It checks equality of
terminal status and of all available labels, advancing to the entire
set of destinations for each label. The comparison closes after
22,003 pairs. Induction gives equality of the whole finite-path
languages, including arbitrary turns around cycles.

Each saved graph has one accepting vertex with a loop adding two
copies of the middle digit, and distinct phase-zero digit pairs on
the outgoing edges of every vertex. Normalize a path by deleting
its **trailing** padding loops. In bases 567617 and 4707137 the
terminal also has an exit, so earlier visits and earlier padding
loops must be retained. Distinct normalized paths have disjoint
forward orbits. Indeed a meeting synchronizes their phases by the
primitive length pattern 001. Continue to phase zero. Equality
then forces the same path up to the shorter length by the distinct
phase-zero labels. Every further pair of the longer path would be
the middle digit twice, forcing only padding and contradicting
normalization. Conversely all k for one path merge, since the
increment is one.

## 5. Growth by width

Let F_b(W) count the normalized paths using at most W pairs.
Decompose the useful graph into strongly connected components.
Ignore a singleton accepting component with only its padding loop.
A nontrivial component with equally many edges and vertices is a
directed cycle. If every remaining recurrent component is such a
cycle, a route in the acyclic component graph allows an independent
number of complete turns in each visited cycle. Consequently the
cumulative count is Θ(W^r), where r is the maximum number of these
components on a route. If r=0 the count stabilizes at the number
of finite routes.

If a strongly connected component has more edges than vertices,
some vertex has two distinct choices within it. Return to that
vertex by a shortest path after each choice. The resulting two
first-return walks can be freely concatenated. The two orders of
one copy of each have equal width and different labels. Fix a
common entry and exit. If the component contains the terminal,
one can append a fixed nonpadding excursion before stopping there.
The number of distinct normalized paths is then at least exponential
in W and at most exponential by bounded outdegree.

| Cumulative growth | Bases | Details |
| --- | ---: | --- |
| Eventually constant | 32 | 41 orbits in total, counting each base separately |
| Linear | 6 | 3921, 34742, 134898, 6692421, 12152589, 25347309 |
| Quadratic | 1 | 12845841 |
| Exponential | 17 | Smallest base 142493 |

The [classification by base](../results/period_three_audit.json)
records each minimum width, digit, finite count or polynomial degree,
and the sizes of the cyclic components. This counts the period-three
mechanism up to padding and time shifts. It counts neither arbitrary
predecessors nor all Lychrel orbits of any of these bases.

## 6. Reproduction

The first command generates the 18-digit example. With other
catalogued bases it uses the same one-pair shortening on the first
shortest route. The verifier checks both small k cases explicitly
for every such route. Use `--phase-zero` for the common cut.
The last two commands regenerate the all-base census and check
whole languages. The census requires a C++20 compiler.

```sh
python3 -B scripts/period_three_word.py 9213
python3 -B scripts/verify_period_three.py
python3 -B scripts/certify_period_three.py --threads 4
python3 -B scripts/verify_period_three.py --audit
```

No literature priority or decimal Lychrel result is asserted.
