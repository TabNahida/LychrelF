# Two hundred bases with ordinary Lychrel families

**English** · [简体中文](ordinary-one-run-families.zh-CN.md) · [Topic index](topics.md)

[All bases and credits](bases.md) · [Proof methods](catalogue-lean.md) · [Period bounds](verified/appendix-frontier/README.md)

This collection supplies a reproducible family in **200 distinct
integer bases**, including **68 odd bases**. The smallest odd
base here is 13. Each entry proves infinitely many positive
integers never reaching a palindrome, including at time zero.
The proofs use ordinary digit reversal and addition. No auxiliary
dynamical system is needed to state or verify a positive example.

The catalogue pools several searches with different coverage.
It does not classify all bases or all possible kinds of growth.
No priority claim is made. In particular it does not decide whether
196 or any other decimal integer is Lychrel.

## 1. Try a complete example

In **base 4501** insert $k$ copies of digit 1500 between these
two lines, reading most significant digit first.

    35 3934 1457 3456 2966 1476 2942 1535
    1535 2942 1475 2965 3457 1457 3933 35

Write the number as $W(k)$. Then $T^8 W(k)=W(k+1)$ for every
$k\ge0$, and none of the eight phases can be a palindrome. A
[standalone integer proof](one-overflow-census.md#1-a-standalone-16-digit-example)
fits in a short Python program. The [base-9213 example](one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof)
takes only three additions per return.

To list all bases, generate the example, print one period of a
different example, or choose a binary orbit code, respectively,

```sh
python3 -B scripts/one_run_catalog.py
python3 -B scripts/one_run_catalog.py 4501 --short
python3 -B scripts/one_run_catalog.py 9213 --short -k 0 --phases
python3 -B scripts/lifted_orbit.py 608818487 0101
```

All entries in an output list are **digits**, written as decimal
integers. Without `--short`, the first digit of every selected
seed is one. The run begins at the midpoint. The `--short`
option is specific to growth one and starts at the next phase
with two middle copies removed.

## 2. Coverage

| Selected period | Growth | Bases | Source |
| ---: | ---: | ---: | --- |
| 3 | 1 | 148 | [Billion-base census](lifted-one-overflow.md) |
| 4 | 1 | 5 | [All bases through 100,001](period-four.md) |
| 4 | 2 | 25 | [All bases through 100,001](period-four.md) |
| 5 | 1 | 12 | [Billion-base single-overflow census](lifted-one-overflow.md) |
| 6 | 1 | 4 | [Single-overflow census](one-overflow-census.md) and a [separate witness](../results/one_run_additional_seeds.json) in base 228826 |
| 6 | 3 | 2 | [Base 4 and base 197](short-period-minima.md) |
| 7 | 1 | 1 | [Minimum over all growth rates](period-seven.md) |
| 8 | 1 | 2 | [Single-overflow census](one-overflow-census.md) |
| 10 | 3 | 1 | [Base 13](base13-one-run.md) |

The [generator](../scripts/one_run_catalog.py) selects a single
witness per base. A shorter width takes precedence. Ties are
settled by the initial digit, then input order. The base 228826
witness comes from a positive search with no exclusion claim
beyond the reported censuses. Several bases admit much richer
families than their selected entry.

* [Base 13](base13-one-run.md) has four branches with two
  arbitrary integer parameters and a verified 101-digit entrance.
* [Base 197](base197-one-run.md) encodes every finite binary
  word and has a verified 369-digit entrance. Choosing $m$ pairs
  from `01` and `10` gives $2^m$ disjoint orbits at each fixed $m$.
* [Fifty further binary codes](lifted-languages.md) separate
  disjoint orbits in the growth-one searches. All 161 useful
  graphs at the three prime periods are classified there.
* [Multiplicity](one-run-multiplicity.md) gives a lower bound
  of order $(b+1)^{D/2}$ for the number of $D$-digit Lychrel integers
  in every selected base. It allows integers on merging trajectories.
  See also the [stronger bounds at bases 13 and 197](odd-one-run-counts.md).

## 3. Why finite checks prove infinite trajectories

Let $b,p,g,w,d$ and $a$ be the base, period, total growth, common
width on each side, middle digit and seed. Set

    A(k) = a[:w] + [d]*k + a[w:].

For each phase $i$ take the word obtained from $A(0)$ and insert $k$
copies of $d_i=2^i d$ modulo $b-1$ at the same cut. The middle already
present has length equal to the preceding number of overflows.
The [integer verifier](../scripts/verify_short_periods.py) checks
this middle, the exact phase lengths, and both $k=0$ and $k=1$
identities, including the returns to $A(g)$ and $A(g+1)$. It also
requires a fixed opposite mismatch within the outer $w$ pairs in
every phase.

Both the value and the fixed-width reversal of a proposed phase
word have form $\alpha b^k+\beta$. The contribution of the
inserted run is a fixed place multiplier times
$d_i(b^k-1)/(b-1)$, and the more significant part gains factor
$b^k$. The same argument applies after reversing the complete word,
even with initial zero digits in the reversal. Equality of two
such expressions at $k=0$ and $k=1$ gives equality for every $k$. The
mismatches remain at fixed outer positions. Induction proves

```math
T^p A(k)=A(k+g)
```

without a palindrome at any time. This criterion can be checked
from an individual seed without repeating a search. For long
words, the verifier computes a candidate sum by columns and
compares it to the exact integer sum by balanced evaluation.

The [transport check](one-run-transport.md) independently recovers
the literal carries, including neutral rows. To replay all selected
examples and the multiplicity controls, use

```sh
python3 -B scripts/verify_one_run_transport.py
python3 -B scripts/verify_one_run_multiplicity.py
python3 -B -m unittest tests.test_short_periods.ShortReturnTests.test_catalogue_interpolation
```

## 4. Exclusions and open problems

The least possible periods and bases are proved only within a
return with fixed finite ends and **one** growing constant run.

| Period | Least base |
| ---: | ---: |
| 1 or 2 | Impossible |
| 3 | 3921 |
| 4 | 2076 |
| 5 | 1634662 |
| 6 | 4 |
| 7 | 5348360272 |

See the [short-period proofs](short-period-minima.md) and the
[period-seven extension](period-seven.md). With growth one and
arbitrary period the least base is [3921](one-overflow-census.md).
At each fixed period the set of bases admitting growth one has
[natural density zero](one-overflow-density.md). Infinitude of
these sets remains open. The [width theorem](one-run-base-bound.md)
makes the base range finite when width and period are both fixed.

In both base six and decimal the minimum possible period is at
least 48. The [two frontier calculations](one-run-frontiers.md)
allow arbitrary widths. Neither larger periods nor other kinds
of interiors are excluded by these results.
