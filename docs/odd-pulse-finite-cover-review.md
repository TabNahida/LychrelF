# Independent radial verification of the complete finite pulse cover

## Outcome and mathematical scope

The [finite sufficient-window scan](odd-pulse-finite-cover-scan.md) passes
independent review with no blocking findings. A separately authored C++
program reconstructs the frozen radial ceiling/floor intervals and scans
the complete progression

    N=24037,24053,...,268435445.

Its complete sequence of 16775714 first-hit records is byte-for-byte
identical to the producer's durable compressed sequence. There are
16775697 hits and exactly seventeen failures. Every hit occurs by
phase 120. All seventeen failed moduli violate a necessary arithmetic
qualification condition.

Combining this finite result with the frozen N>=2^28 theorem and the
complete odd-root classification for L<=8004 closes the qualifying
odd-root pulse class: every stationary-positive, two-critical,
valuation-two odd-root reference has complete incoming-superset extinction
by J-1 in the necessary L-pair inverse-prefix relation.

The local finite cover also applies to either root parity whenever its
recorded phase lies within the usable horizon. This review does not
independently classify smaller even-root orders. It makes no assertion
of unrestricted auxiliary termination, all-width entry, finite-center
realization, earlier-window unreachability, or new ordinary Lychrel seeds.

The frozen predecessor is
`results/residual_pulse_checkpoint_verification.json`, SHA-256
`b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84`.
Its 2216 direct non-overview bindings across 2201 distinct paths remain
unchanged. This is a new bounded sufficient-window computation, not a
rerun of historical raw frontiers or tests.

## 1. Completeness of the residual progression and time horizon

The frozen large-modulus theorem handles every qualifying N>=2^28.
The frozen signed-gcd classification handles every qualifying odd-root
reference with L<=8004, without a bound on N. A remaining odd-root
instance must therefore have

    N<2^28, L>8004.

Qualification gives L=4 modulo eight and L<N/3. Consequently

    L>=8012, N>24036, P=L/2>=4006.

Together with N=5 modulo sixteen this is exactly the progression
enumerated above. Its count is

    floor((2^28-1-24037)/16)+1=16775714,

and its last member is 268435445. No coprimality, factorization,
primality, or apparent orbit behavior is used to skip a modulus.

At every tested even phase 2<=t<=3998, one has t<=P-8. The
four-column witness therefore ends at t+4<=P-4<P-3=J-1,
inside the usable interior reference segment. The endpoint requirement
is part of the proof, not something inferred from finding an interval
hit. In fact the recorded successful starts satisfy t<=120, giving
extinction by 124 throughout this residual range.

## 2. Independent interval derivation from radial endpoints

The independent implementation uses the frozen
[four-column theorem](odd-pulse-short-memory-fatal-words.md) in its
radial form, before the producer's modular endpoint expansion. Put

    m=(N-9)/4,
    S=2t-3+4 floor((t-2)/3),
    l=ceil((7m+S-6)/16),
    u=floor((23m-S-12)/32).                             (1)

The local size condition is m>=9S+24. At an even phase, every actual
history from the critical seed has |s_t|<=S, the exact lifted identity,
and the required congruence s_t-2d_t=3 modulo four. Earlier ordinary
and exceptional boundary contacts are retained in this all-history
bound. Relative root parity does not enter these local premises.

For a class-C reference, w=r+2. For class A, w=r+2m+6. Their
complements are the antipodal coordinate intervals. Thus the exact
integer fatal set is

    [l+2,u+2] union [l+2m+6,u+2m+6]
      union their antipodes modulo N.                 (2)

The reviewer checks the four radial candidates

    w-2, w-(2m+6), (N-w)-2, (N-w)-(2m+6)

against [l,u]. This does not use the producer's multiplied modular
inequalities. All numerators in (1) are positive when the size guard
passes, so C++ integer division implements floor, and adding fifteen
to the first numerator implements its ceiling exactly.

For w=0 the reviewer uses the representative N for its opposite.
This causes no false hit: both zero and N lie strictly outside the
two positive bands in (2). Indeed u< m under the size guard,
so u+2m+6<3m+6<N, while both lower endpoints are positive.
The producer instead uses canonical zero explicitly. Their complete
streams nevertheless agree on every modulus, including nonunits.

To check the correspondence with the producer, substitution of
m=(N-9)/4 gives the real intervals

    C=[(7N+4S+41)/64,(23N-4S+1)/128],
    A=[(39N+4S+9)/64,(87N-4S-63)/128].                  (3)

An integer lies in a real interval precisely when it lies between its
ceiling and floor. Hence (2) and (3) have identical endpoint behavior;
no inward approximation or floating-point decision appears. The A/C
shift is 2m+4=(N-1)/2, retaining the integer offset that a replacement
by N/2 would lose.

The companion additionally checks exact rational endpoints at and
adjacent to selected band boundaries, and recomputes selected complete
first-hit searches using modular exponentiation instead of the C++
coordinate recurrence.

## 3. Complete iteration and safe stopping

The actual seed-coordinate law at even phases is

    w_t=-3*4^((t-2)/2) modulo N.

The reviewer starts at w=N-3 when t=2, then updates w to 4w
modulo N after a failed phase and increases t by two. This is exactly
the displayed formula. It stops at the first sufficient hit, or when
the local-size guard fails, or after phase 3998.

The budget S in (1) increases with t. Once m<9S+24, later starts
cannot satisfy that local theorem. Stopping there loses no eligible
certificate. A failed search only reports that this sufficient test
did not succeed; it is never interpreted as survival of a raw pulse.

Each modulus contributes exactly two output bytes: its first-hit phase
in little-endian unsigned 16-bit form, with zero reserved for failure.
The implicit order of records is the full arithmetic progression.
The reviewer closes and checks the output streams, verifies the exact
record count and final modulus, then compares every decompressed byte
with the producer archive. The shared stream has 33551428 bytes and
SHA-256

    4481c6b5a8f0f72bac2b12b5b6db970aaa61831ed7feb675eb21e1b304a2c3eb.

This comparison covers each individual modulus, not just an aggregate
count or a potentially colliding short hash. The reviewer also recovers
the complete phase histogram, failures, and sum of first-hit phases
492473576 from its own binary sequence. Independently recomputed failure
stopping phases recover the producer's 246261907 tested phase points.

The two implementations were written independently. The reviewer had
not read the producer implementation when its full scan completed.
After the complete stream comparison, the producer was read for its
arithmetic-width and early-stopping audit.

## 4. Arithmetic-width and boundary audit

The independent implementation uses signed 64-bit integers for all
modular and interval arithmetic. Across the full run,

    N<=268435445, m<=67108859,
    t<=3998, S<=13321, 0<=w<N.

Consequently 4w<2^30. The largest ceiling numerator is bounded by
7*67108859+13321+9<2^29, and the floor numerator is bounded
by 23*67108859<2^31. The negative radial differences are retained
as signed integers, so no unsigned underflow can turn them into a
spurious hit. All counters and the phase sum use 64-bit unsigned
integers; even the crude sum bound 16775714*3998 is below 2^36.
The two-byte output safely contains every phase up to 3998.

The producer uses unsigned 64-bit mathematical arithmetic. Its expanded
coordinate 128w and interval numerators are below 2^35. Subtracted
numerators stay positive after N>=36S+105. The only intentional
wraparound is in its auxiliary FNV digest, which is not used as the
sole comparison evidence. No integer overflow, underflow, or numerical
trigonometry is involved in either sufficient test.

## 5. All failures are incompatible with qualification

The complete failed set is

    28197,41605,125829,153957,163845,267813,449829,
    617093,652805,791845,2621445,3406053,10496005,
    41893605,41943045,115050789,167731205.

For sixteen of these, gcd(N,30)>1. Every qualifying reference has
gcd(N,30)=1, so those cases are excluded immediately. The sole
remaining modulus has

    617093=43*113*127,
    (-2)^7=1 modulo 43, (-2)!=1 modulo 43.

Since seven is prime, the local order is exactly seven. No power
of -2 can equal -1 in this odd-order subgroup. This contradicts
the necessary qualifying identity (-2)^P=-1 after reduction modulo
43. It also conflicts with the required local two-adic order valuation.
No large factorization or discrete-logarithm assumption is needed for
this exclusion.

The independent checker verifies all sixteen gcd exclusions and this
small local-order certificate directly. Thus every qualifying modulus
in the residual progression has a valid sufficient window. This is
the additional arithmetic step needed after the scan; the seventeen
failed tests themselves were never claimed to be actual survivors.

## 6. Composition and reproduction

For a qualifying odd-root reference, split into three exhaustive cases:

1. N>=2^28: use the independently reviewed half-character memory theorem.
2. N<2^28 and L<=8004: use the frozen complete signed-gcd classification
   and its nine exact extinction certificates.
3. N<2^28 and L>8004: use the complete cover and exclusions above.

Each case gives extinction of the complete critical-seed incoming
superset by J-1, with every earlier boundary history allowed. The
inherited history reduction then supplies its third normalized reset
and fourth avoiding-chain exclusion in the same necessary prefix
relation. The ordinary reverse-and-add problem requires additional
dynamical connections and is not settled by this composition.

Reproduce this new independent full-range check with

```sh
python3 -B scripts/odd-pulse-finite-cover-review.py
```

It compiles the reviewer-owned C++ implementation in a temporary
directory, reruns this new finite cover, compares every record with the
saved producer archive, checks selected Fraction-based witnesses and
boundary endpoints, proves the small failure exclusions, and preserves
all frozen baseline bindings. The result report binds the reviewed
sources and records the full-stream digest. It does not invoke the
producer, historical raw replays, or historical test suites. This is
a bounded computer-assisted proof component with independent exact
implementations, not a proof-assistant formalization.
