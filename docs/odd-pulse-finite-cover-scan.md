# An exhaustive finite sufficient-window cover

## Result and exact scope

The new standalone integer scan covers every N=5 modulo sixteen in

    24037<=N<2^28

except the seventeen values listed in Section 4. It tests every usable
even phase from 2 through 3998, with the inherited elapsed-time memory
budget. Every covered modulus has a first four-column fatal-region visit
by phase 120, and hence a sufficient extinction certificate by phase 124
whenever the qualifying reference hypotheses and phase horizon apply.

The scan contains exactly 16775714 moduli; 16775697 are covered. It is
an exhaustive scan of a necessary arithmetic superset. It does not test
which moduli actually have qualifying references and does not simulate
raw outer pulse histories. A failed sufficient-window test is not a
surviving pulse or a Lychrel counterexample. The separate arithmetic
classification of the seventeen failures is needed to turn this cover
into closure of the residual qualifying class.

The local theorem is independent of relative root parity. Accordingly
the finite cover applies to either root parity whenever L>8004. Its
initial motivation is the residual odd-root range in the frozen
[residual checkpoint](../results/residual_pulse_checkpoint_verification.json).
The present note alone does not classify all smaller orders or claim
unrestricted auxiliary termination or ordinary Lychrel existence.

## 1. Why these finite limits include the residual range

In the qualifying stationary-positive, two-critical, valuation-two
setting, put

    b=2m+1, N=4m+9, L=ord_N(-2), P=L/2, J=P-2.

The inherited arithmetic gives N=5 modulo sixteen, L<N/3, and
v2(L)=2. Therefore L>8004 implies L>=8012 and N>24036. If also
N<2^28, the modulus is in precisely the finite residue progression
scanned here. Moreover P>=4006, so every tested even start

    2<=t<=3998

satisfies t<=P-8. Its four columns are in the usable interior segment
of the inherited pulse reduction, ending at t+4<=P-4<J-1=P-3.

The earlier uniform memory theorem already covers N>=2^28. The bounded
odd-root classification through L=8004 is archived separately. Neither
result is rerun or inferred from the new finite cover.

## 2. The exact sufficient test at each even phase

The all-history cocycle and the modular reference law give

    S=F(t)=2t-3+4 floor((t-2)/3),
    w_t=-3*4^((t-2)/2) modulo N.

The positive-coordinate C and A intervals in the frozen
[four-column theorem](odd-pulse-short-memory-fatal-words.md) are

    C=[(7N+4S+41)/64, (23N-4S+1)/128],
    A=[(39N+4S+9)/64, (87N-4S-63)/128],

together with their antipodes modulo N. The theorem requires N>=36S+105.
The exact seed congruence is inherited by every actual history, even
after exceptional switches. No assumption of zero accumulated correction
is made here.

For an integer coordinate w, membership is tested by integer inequalities:

    C: 14N+8S+82 <=128w<=23N-4S+1,
    A: 78N+8S+18 <=128w<=87N-4S-63.                 (1)

The antipodal test replaces w by (-w) modulo N. When w=0, that antipode
is zero rather than N. The producer explicitly retains this case because
the arithmetic superset includes nonunits. For actual qualifying unit
references it does not occur.

These tests are exactly the ceiling/floor integer endpoint conditions;
there is no floating-point rounding or inward approximation. A successful
test and t<=P-8 imply extinction of the complete incoming superset by
t+4. The A shift from C is (N-1)/2, as retained in (1); using N/2 or
(N+3)/2 would change integer endpoint behavior.

## 3. Exhaustive enumeration and safe early termination

The [producer](../scripts/odd-pulse-finite-cover-scan.cpp) visits
N=24037,24053,... below 2^28, with no factorization or coprimality filter.
For each modulus it starts at w=N-3 and updates w to 4w modulo N after
each failed even phase. It stops at the first hit and records that phase.

If N<36F(t)+105, it records a cover failure immediately: F(t) is
increasing, so no later phase can pass the local-size premise. Otherwise
it continues through phase 3998. A modulus without a hit at that point
is recorded as a phase-horizon failure. Neither stopping condition
asserts survival of the actual pulse.

All mathematical calculations use unsigned 64-bit integers. Here
N<2^28, 0<=w<N, and F(3998)=13321. Thus 4w<2^30, 128w<2^35,
and every interval numerator is below 2^35. The subtraction expressions
in (1) are positive whenever the local-size guard passes. There is no
integer overflow or unsigned underflow in any mathematical test.
Only the auxiliary 64-bit FNV-1a witness-stream digest intentionally
uses unsigned wraparound; no conclusion is based on that digest alone.

For each modulus the producer can write the first-hit phase as a two-byte
little-endian unsigned integer, using zero for a failure. The durable
[compressed stream](../results/odd-pulse-finite-cover-phases.u16.gz)
contains all 16775714 words in ascending modulus order. It decompresses
to 33551428 bytes with SHA-256

    4481c6b5a8f0f72bac2b12b5b6db970aaa61831ed7feb675eb21e1b304a2c3eb.

This complete stream permits a per-modulus comparison of independent
implementations, stronger than comparing a count or phase histogram.
The gzip file is deterministic, with zero timestamp, and is 402465 bytes.

## 4. Complete failure list and compressed statistics

The [full producer report](../results/odd-pulse-finite-cover-scan.json)
records all failures, the first-hit histogram, interval counts, successive
delay records, and stopping-phase counts. The failure list is:

| N | Last tested phase | Reason |
| ---: | ---: | :--- |
| 28197 | 234 | local size guard exhausted |
| 41605 | 346 | local size guard exhausted |
| 125829 | 1048 | local size guard exhausted |
| 153957 | 1284 | local size guard exhausted |
| 163845 | 1366 | local size guard exhausted |
| 267813 | 2232 | local size guard exhausted |
| 449829 | 3748 | local size guard exhausted |
| 617093 | 3998 | phase horizon exhausted |
| 652805 | 3998 | phase horizon exhausted |
| 791845 | 3998 | phase horizon exhausted |
| 2621445 | 3998 | phase horizon exhausted |
| 3406053 | 3998 | phase horizon exhausted |
| 10496005 | 3998 | phase horizon exhausted |
| 41893605 | 3998 | phase horizon exhausted |
| 41943045 | 3998 | phase horizon exhausted |
| 115050789 | 3998 | phase horizon exhausted |
| 167731205 | 3998 | phase horizon exhausted |

There are seven local-size failures and ten phase-horizon failures.
The exhaustive scan evaluates 246261907 even-phase points. The sum of
all successful first-hit phases is 492473576; the maximum is 120,
attained by three moduli. The first record attaining it is N=192180821,
with S=393 and w=158744496 in the antipodal C interval. This yields
sufficient extinction by 124 under the qualifying hypotheses; it is not
a claim of the first empty raw frontier.

A preliminary run on 24037<=N<2^20 tested 64034 moduli and found ten
failures. It evaluated 700096 phase points, with maximum first hit 84.
The [benchmark report](../results/odd-pulse-finite-cover-benchmark.json)
retains those results. The observed preliminary runtime rounded to
0.00 seconds at centisecond resolution; the full run took 1.16 seconds,
with 3524 KiB reported maximum resident set size. These machine-specific
measurements justified running the complete range; they play no part in
the mathematical conclusion.

## 5. Reproduction and independent comparison

The producer is standalone C++17 with no external libraries:

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion \
  scripts/odd-pulse-finite-cover-scan.cpp \
  -o /tmp/odd-pulse-finite-cover-scan
/tmp/odd-pulse-finite-cover-scan \
  --phase-output /tmp/odd-pulse-finite-cover-phases.u16 \
  > /tmp/odd-pulse-finite-cover-scan.json
python3 -B scripts/odd-pulse-finite-cover-controls.py
```

The archival control script reads the existing producer report and
compressed stream. It checks every stored phase word, the exact progression
size, all aggregate statistics, the benchmark prefix, selected record
witnesses, and every failed modulus against the rational endpoint test.
It checks provenance and preserves all 2216 direct non-overview bindings
of the residual checkpoint across 2201 distinct paths. It does not rerun
the full producer, historical raw scans, or test suites.

A separately authored implementation used radial integer endpoints

    l=ceil((7m+S-6)/16), u=floor((23m-S-12)/32),

then shifted by 2 and 2m+6 and complemented. It independently scanned
the entire residue progression. Its complete two-byte first-hit stream
was compared byte for byte with the producer stream and was identical.
The independent review package records that implementation and its own
source bindings. No claim of proof-assistant formalization is made.

The next composition step is to classify the seventeen failed moduli
arithmetically and combine that result with the inherited large-N and
bounded-order theorems. Keeping these steps separate prevents a sufficient
local cover from being mistaken for a classification of qualifying roots.
