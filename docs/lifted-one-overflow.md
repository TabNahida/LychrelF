# A billion-base census at periods three and five

At one digit of length growth, the [second congruence](one-overflow-congruence.md)
allows a much smaller search. The following are complete results
for one growing constant run with arbitrary fixed boundaries. A
return need not be marked for a palindrome test during the exclusion.
Every positive result below has a separate nonpalindromicity proof.

| Period | Bases through | Middle alignments searched after the lift | Accepting bases | Odd accepting bases | Least base |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1,000,000,000 | 17,492,711 | 148 | 54 | 3,921 |
| 5 | 1,000,000,000 | 1,007,026 | 12 | 4 | 1,634,662 |
| 7 | 16,129,000,001 | 992,187 | 1 | 0 | 5,348,360,272 |

At period three this covers **all** growth rates, since the
[endpoint bound](universal-exterior-growth.md) and the necessary
middle denominator force growth one. The [period-seven
calculation](period-seven.md) deals separately with larger growth
rates through the least accepting base. Do not use the period-five
row to exclude growth two. The [short-period census](short-period-minima.md)
does cover both rates through two million.

The [machine-readable results](../results/lifted_one_overflow.json)
give a shortest common-cut seed, middle digit, schedule and a fixed
opposite mismatch for each phase of every hit. Phase zero is just
after the overflow. Use [the catalogue](../scripts/one_run_catalog.py)
with `--short` for a formula with two fewer digits. The period-five
example at base 608,818,487 has **36 digits** in this form.
The period-seven example has **4,708 digits**.

The [full language classification](lifted-languages.md) gives all
accepting paths at every base in the table, including fifty explicit
binary codes for disjoint forward orbits.

## 1. Consequences of the finite ranges

The [width bound](one-run-base-bound.md) at period three gives
b<=916,672,133 for w<=12. In the present census exactly two bases
have a minimum width at most twelve. They are 9213 at width ten
and 1826084 at width twelve. Thus this list is complete even
without imposing a bound on b. The more detailed
[language classification](one-run-period-three.md) covers all
cases through 56,181,149. Its 56 shortest widths and digits agree
with the overlapping portion here.

The twelve period-five bases at one overflow are as follows.

| Base | J | Common width |
| ---: | ---: | ---: |
| 1,634,662 | 21 | 136 |
| 1,965,246 | 11 | 57 |
| 80,944,070 | 4 | 22 |
| 106,862,240 | 24 | 44 |
| 232,967,543 | 6 | 413 |
| 331,013,568 | 15 | 607 |
| 438,406,279 | 4 | 382 |
| 527,705,282 | 27 | 405 |
| 608,818,487 | 23 | 19 |
| 662,778,637 | 9 | 611 |
| 664,305,666 | 21 | 81 |
| 746,524,982 | 25 | 767 |

The census is consistent with the [fixed-period density
theorem](one-overflow-density.md). It leaves infinitude open.

## 2. Exact enumeration

Here B=2^p-1 is 7, 31 or 127, always prime. The nonextreme middle
requires B to divide n=b-1. Digit sum then requires a second factor
of B. Write n=B^2 k, d=B k J, 1<=J<B and L=2^(p-1), D=L-1.
The [congruence theorem](one-overflow-congruence.md) gives

    J k = 4 floor(J/2) modulo B.

The producer enumerates k then J and checks this form. The audit
enumerates J first and assigns k to progressions using the stable
congruence L^2 d=B floor(J/2) modulo B^2. Python independently
counts the progression members by modular inverses. No other
filter, such as the mod-four exclusion, is needed here.

### Integer coordinates

Use the notation of the congruence theorem. It proves that the low
and high outgoing bits agree on every row of an accepting path,
even at a neutral sum. Every such cut is represented by (A,h,C),
where h is the ordinary high-carry integer and C the overflow low
bit. Calculate

    A-h = L V+t,       0<=t<L,
    U = B^2 V+4L h+4D t.

The stable cut has A=(L d-2B floor(J/2))/B^2, h=floor(J/2)
and C=J mod 2. Given an inner cut, the next **outward** cut
satisfies

    A' = k(2t+C)-D V-h-t,      h'=t.

Try both choices for C'. Given the outer cut instead, set t=h'
and choose C. The unknowns V and h satisfy

    D V+h=k(2t+C)-t-A',        0<=h<=D.

This leaves one quotient and remainder, or two at a tie. Both
directions check actual digit feasibility. At phase zero the low
and high digits are U-C+C' and U'-C'+C. Thus U and U' must
lie in [0,n] on any accepting path. In detail, an overflow with
equal output bits has input U+nC and offset U-C. Together with
the offset bounds this forces 0<=U<=n at every nonroot cut.

The all-zero exterior code cannot occur at an interior layer on
such a path. With all inner entries zero, the ordinary block
equation forces zero initial sum and zero outer ordinary bits.
The phase-zero digits force the other outer entries zero too.
This cannot start canonically with a leading one. Hence the
special exterior conditions can be applied on this code alone.

### Independent audit

The [producer](../scripts/lifted_one_overflow.cpp) uses the
coordinates above. The [auditor](../scripts/audit_lifted_one_overflow.cpp)
uses the untransformed offset and carries. It solves the first
sum from the outer cut, trying both quotient choices, and undoes
ordinary columns one at a time from the other end. The no-exception
theorem is common to both methods. The earlier census in the
overlapping interval used unrestricted carries.

Each program grows two breadth-first searches, one from each end.
One selects the next side by cumulative expansions, the other by
the size of its pending layer. Each finishes a distance layer
unless the two reached sets intersect. Immediately before the
first intersection the two disjoint balls of radii i and j
exclude every path of length at most i+j. A meeting during the
next layer proves distance i+j+1. Exhaustion of either side
without a meeting proves absence. Each program compares full keys
and aborts on its resource guard.

| Period | Producer expansions | Audit expansions |
| ---: | ---: | ---: |
| 3 | 381,785,271 | 365,875,332 |
| 5 | 23,022,297 | 28,075,722 |
| 7 | 27,252,812 | 36,465,684 |

The [combiner](../scripts/certify_lifted_one_overflow.py) checks
coverage and every nonzero distance. It reconstructs the complete
words and calls the [integer verifier](../scripts/verify_short_periods.py).
That verifier checks two consecutive middle lengths and each fixed
mismatch. Both the word and its reverse are affine in the place
multiplier of the variable run, so the two equalities prove all
nonnegative lengths. The [end-length theorem](one-overflow-ends.md)
justifies the shortened version, including length zero.

```sh
python3 -B scripts/certify_lifted_one_overflow.py --threads 4
python3 -B scripts/one_run_catalog.py 608818487 --short
python3 -B scripts/one_run_catalog.py 5348360272 --short
```
