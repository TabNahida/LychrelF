# A binary language of ordinary Lychrel numbers in base 197

**English** · [简体中文](base197-one-run.zh-CN.md) · [Topic index](topics.md)

Let $T$ add a positive integer to its ordinary base-197 reversal.
There is a family $N(s,k)$ indexed by **every finite binary word** $s$
and every integer $k\ge0$, with

```math
\begin{aligned}
T^6(N(s,k)) &= N(s,k+3),\\
\mathrm{length}(N(s,k)) &= 378+214\mathrm{count}_0(s)+256\mathrm{count}_1(s)+k.
\end{aligned}
```

The first and last digits are unequal in every phase. This proves
ordinary Lychrel existence in base 197. The construction below gives
exponentially many disjoint trajectories. There is no decimal claim
and no claim of priority in the literature.

We also classify all returns of the [one-run type](one-run-period-automaton.md)
at their shortest possible period, six. Longer periods or a different
growing interior are outside this classification.

## 1. A short proof from one literal seed

The [integer certificate](../results/base197_one_run_audit.json)
lists six seeds, with each base-197 digit given as a decimal integer
in most-significant-first order. The field `integer` is a decimal
encoding of the same number. The digits can also be obtained directly
from the [generator](../scripts/base197_word.py).

Here is an independent check of the first 378-digit example requiring
only Python's integer arithmetic and the certificate. It proves all
k, without needing the classification.

```python
import json
from pathlib import Path

rows = json.loads(Path("results/base197_one_run_audit.json").read_text())["seeds"]
row = next(r for r in rows if r["bulk"] == 28)
W = row["digits"]
assert len(W) == 378 and all(0 <= x < 197 for x in W)

def value(word):
    n = 0
    for d in word:
        n = 197*n+d
    return n

def add(word):
    n = value(word)+value(reversed(word))
    digits = []
    while n:
        n, d = divmod(n, 197)
        digits.append(d)
    return digits[::-1]

def seed(k):
    return W[:189]+[28]*k+W[189:]

a, b = seed(0), seed(1)
for i in range(6):
    assert len(a) == 378+i//2
    assert a[0] and a[0] != a[-1]
    assert b == a[:189]+[28*2**(i%3)]+a[189:]
    a, b = add(a), add(b)
assert a == seed(3) and b == seed(4)
```

For each i, insert k copies of the indicated digit at that same
cut of the word a at phase i. Both the resulting word and its
reversal are affine in 197^k by the geometric series formula.
The steps checked at k=0 and 1 give the same affine identities at
all k >= 0, including the last step with k increased by three.
The insertion leaves both endpoints unchanged. This proof concerns
a single family and is independent of the search engine.

A **369-digit** entrance is also available among the [saved
digits and integers](../results/odd_short_entries.json). Start from
the 378-digit word above, take three additions, then delete seven
central copies of 28 to get a 372-digit word. Fifteen additions from
that word reach the displayed family with k=2. A bounded inverse
search over pair sums found the shorter seed, which reaches the
372-digit word in eleven steps. A [literal replay](../scripts/verify_odd_short_entries.py)
checks all 26 steps, including the initial and intermediate mismatch
tests. No inverse search assumption or shortest-seed claim is needed.

## 2. The complete shortest-period graph

The [extreme-digit argument](one-run-boundary-dynamics.md) excludes
the constant zero and maximum interiors. For the remaining digits
the recurrent doubling orbits modulo 196 have periods given by
multiplication by two modulo odd divisors of 196. Those divisors
are 1, 7, 49. The divisor 1 gives only the excluded residue zero.
Modulo 7 the order is three. Modulo 49 neither 2^3 nor 2^6 is one,
and a period must be a multiple of three by reduction modulo 7.
Thus through period six only digits 28,56,84,112,140,168 can occur,
and only periods three and six need checking. The [endpoint bound](universal-exterior-growth.md)
gives growth at most half the period.

The [deferred-carry construction](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths)
exhausts the resulting nine overflow necklaces. Only 010101
accepts. All six initial digits are attained. The
[complete useful grammar](../results/base197_one_run.json) keeps
the separate first-layer root 0. A transition from u is recorded
in `arcs[str(u)]` as a destination v and a sequence of radial
layers. Each layer has twelve digits, first the six low digits and
then the six high digits. Read the high digits from outside inward
and the low digits in reverse order. At terminal v insert k copies
of `terminal_digits[str(v)]` for phase zero. For phase i double the
digit i times modulo 196 and add floor(i/2) to the run length.

| Graph | Vertices | Labelled edges | Useful vertices |
| --- | ---: | ---: | ---: |
| Deferred carries | 183,927 | 185,896 | 3,195 |
| Both carries explicit | 1,449,003 | 1,464,570 | 3,237 |

There are 3,237 useful edges in the first graph. Contracting internal
nonterminal vertices with one incoming and one outgoing edge leaves
82 junctions. The root has a unique first edge with low digits
(194,195,194,195,194,195) and high digits (1,196,1,196,1,196).
Thus **every route** has the required mismatches. The shortest
first-acceptance widths are 189 for digits 28,56,112 and 198 for
84,140,168. Each accepting junction has only a padding loop whose
digit is the current middle digit on both sides. Stop at first
acceptance to avoid padding ambiguity. Phase-zero opposite digit
pairs distinguish all outgoing choices at every expanded vertex.
Therefore first-acceptance paths at the same width give different
words. This counts the displayed alignment, without factoring out
time rotations.

The [C++ traversal](../scripts/one_run_graph.cpp) finds the graph,
trims it and replays the surviving edges with all their digits.
The [verifier](../scripts/verify_base197_one_run.py) recovers each
carry cut from the root and checks the same arrival cut on all
paths to a vertex. It verifies every digit, every terminal and
every local transition. This suffices for arbitrary concatenations.
A separate [raw search](../scripts/base197_raw_graph.cpp) retains
the full high carry and buffer everywhere and enumerates initial
low digits and all possible high carries. Comparing complete sets
of next labels and terminal digits from reachable pairs of subsets
closes after 3,195 pairs. This proves the reverse inclusion as well,
up to time rotation, padding and a shift of the middle length.

## 3. Counting and a free choice of binary digits

The 17 classes in `counting_graph` identify junctions with equal
terminal status and identical multisets of (edge length, destination
class). The verifier checks this condition for every junction.
Consequently a class route always lifts, and multiplicities count
the distinct choices. Use the following routes, choosing the first
listed arc in case of a tie.

| Part | Successive classes | Added radial pairs |
| --- | --- | ---: |
| Entry | 0 1 2 3 4 5 | 122 |
| Bit 0 | 5 10 12 3 4 5 | 107 |
| Bit 1 | 5 10 12 13 11 5 | 128 |
| Exit | 5 10 14 15 | 67 |

The repeated class 5 need not be the same junction. Every junction
in the class offers the same alternatives. The two bit routes
and the exit separate at their first different class. Each bit
adds its width at both ends. This proves the formula in the opening
statement.

In particular choose $s$ as $m$ successive pairs, each `01` or `10`, and
put $k=0$. This gives $2^m$ distinct words of length $378+470m$.
If two trajectories meet, their future overflow sequences agree,
so the two times have the same parity. The lengths have grown by
floor(time/2) from equal starting lengths, so the times coincide.
Continuing to a multiple of six would then give identical phase-zero
words for different codes, impossible by unique parsing. This
establishes disjointness for the indicated set at each m.

For the full first-acceptance language, the coefficient of z^w in

    3 z^109 (z^80 + z^89 + z^123 - z^217 - z^223 + z^328)
    -----------------------------------------------------
    (1-z^100)(1-z^107-z^128-z^143-z^150+z^250+z^271-z^355)

counts routes with w radial pairs. Indeed let F_i be the series
from class i, setting F_15=1 and using F_i=sum z^l F_j on all
other rows with multiplicities. With A=F_4, L=F_5, M=F_6, substitution
gives

    F_0 = 3 z^109 A / (1-z^100),
    A   = z^13 L + z^26 M,
    L   = z^67 + z^128 L + z^94 A,
    M   = z^63 + (z^30 + z^235)L + z^143 M.

Eliminating A,L,M gives the displayed fraction. As an independent
check, the verifier uses the sum of maximum outgoing lengths as a
degree bound on both determinants in Cramer's rule. After cross
multiplication degree at most 1,062 suffices. The complete coefficient
comparison through that degree therefore establishes a polynomial
identity. The count concerns routes before padding, not orbit classes.

## 4. Reproduction

```sh
python3 -B scripts/base197_word.py 0110 -k 2
python3 -B scripts/verify_base197_one_run.py
python3 -B scripts/verify_odd_short_entries.py
python3 -B scripts/certify_base197_one_run.py
python3 -B scripts/verify_base197_one_run.py --audit
```

The last command compiles the independent C++20 checker in a temporary
directory. For a stronger length-by-length count allowing arbitrary
predecessors, see [the two counting bounds](odd-one-run-counts.md).
