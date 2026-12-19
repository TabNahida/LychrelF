# Independent review of the complete pulse and stationary-growth paper

## Conclusion and scope

The [completion paper](odd-pulse-completion-research-continuation.md)
passes mathematical review. Its three-way pulse composition is exhaustive,
and the resulting two-critical theorem supplies the precise extinction
premise used in the separately reviewed all-width growth deduction.
The zero-critical extension in Section 7 is valid at every defined time,
including times zero and one. Combining it with the frozen one-critical
and new two-critical results proves the stated common valuation-two bound.
No blocking mathematical issue remains.

This is a review of the written deductions and archived evidence, not a
new finite search or a rerun of the producer/checker programs. The prior
two-critical certificate review remains unchanged. The conclusions concern
stationary blocks in the retained-width auxiliary map; they neither prove
arbitrary auxiliary termination nor construct a new ordinary Lychrel seed.

## 1. Exhaustive pulse composition

The analytic premise covers every qualifying N>=2^28, with either root
parity and every earlier boundary history. The half-character review
explicitly supplies extinction by J-1, including the terminal-phase audit;
the paper does not infer this endpoint from an asymptotic memory estimate.

For L<=8004, the odd and even ratio-logarithm branches are disjoint and
exhaustive. The even generator follows from (3/5)^(2h)=-1 and
4^h=-1, with L=4h and h odd. Divisibility by the gcd is used only to
generate candidates. Exact order, a common global ratio logarithm, and
positivity remain necessary checks, including for composite moduli.
The saved independent reconstruction agrees with all reported counts:
1001 gcds, 626 nontrivial gcds, 5037 divisor incidences, 1052 congruence
candidates, 431 exact-order cases, 83 odd logarithms, 27 qualifiers,
and 202 distinct factor primes. The 26 direct windows and the centered
N=1781 certificate cover all 27 cases. At that exception, the all-history
budget 293 is below the necessary centered-survival memory 439, and
extinction by 91 precedes J-1=99.

The saved odd/even union has 36 distinct moduli, exactly 21 below 24037,
and minimum 1781. Any qualifying N<24037 satisfies L<N/3<8012 and
L=4 modulo eight, hence L<=8004. Thus the minimum claim follows from
a complete order classification, rather than an unsupported modulus scan.

The remaining range has 24037<=N<2^28 and L>=8012. Its full necessary
modulus progression has 16775714 members. Every even tested phase
t<=3998 obeys t<=P-8, so a four-column witness ends before J-1.
The independent report records equality of every byte of the two full
witness streams, 16775697 hits, and the complete seventeen-element
failure list. The local theorem and all-history budget do not require
odd root parity. Sixteen failures violate coprimality with 30; the last
has an order-seven reduction modulo 43 and cannot satisfy the required
antipodal identity. Failed sufficient tests are never called survivors.
Both the size and order partitions therefore close without a gap.

## 2. The two-critical growth interface

The supplied extinction premise concerns the complete first-site incoming
superset, not selected reachable trajectories. It ends at absolute
i1+(P-3)=i2-3, before the first possible second-site modification at
column i2-2. Therefore every first-site length-one interval word has an
empty twofold predecessor language, irrespective of its second interval.
This stronger statement removes P_(1,1), which terminal parity alone
would not exclude. The frozen length-two exclusions leave only P_(0,1),
whose threefold predecessor language is empty.

These unrestricted languages give the four-edge conclusion even when
earlier words equal S. That is the necessary hypothesis for stationary
self-edge padding, no loss followed by recovery, and the reflected
short-source argument. The paper then correctly covers all four possible
entry horizons from width 2L-1. Its third-horizon contradiction uses the
terminal first-carry parity for every path into P_(0,1), together with
actual center closure a_L=d_L at source width 2L.

The three saved control bases and their complete language certificates
support the implementation. They are not used to establish the unbounded
extinction premise or to infer the all-width theorem by sampling. The
frozen independent growth review already checks that implication and
every saved necessary and finite-center language.

## 3. Zero-critical growth, including times zero and one

Take a stationary-positive odd b>=51 with no critical site, and let
L=len(S) for its primitive ordinary stationary root word. The interval
theorem applies because b>5. Its complete intermediate classification
has only S when q=0, so

    W2 -> W1 -> S implies W1=S.

Every actual map from width at least 2L supplies a full necessary edge.
The last two edges before any first entry at time at least two would
contradict that entry. Thus entry, if it occurs, is at time j=0 or j=1.
A departure and first recovery contradict the same two-edge conclusion;
stationary self-edges permit padding if needed. There is no avoidance
condition on the predecessor language.

For a width-(2L-1) source, its first image Y has width 2L. Conditional
entry from Y leaves only horizons one and two from the short source.
At horizon one Y=S and the stationary self-edge puts Y in Pre(S).
At horizon two the actual next edge puts Y in Pre(S). Both contradict
the universal finite Pre_(2L-1)(Pre(S)) emptiness lemma. Smaller sources
must cross width 2L-1 before fitting an S block, and are excluded too.

Now select any defined iterate with outside S-depth d>=1, from initial
width n. The preceding paragraph gives n>=2L. Strip S at its first
entry j<=1, explicitly permitting j=0. No recovery ensures persistence
until the selected iterate, and exact stationary padding supplies actual
defined residual maps throughout that interval. The residual starts at

    n'=n+j-2L<=n-(2L-1)<n.

For d>=2 its selected iterate has depth at least d-1. Strong induction
on initial width gives

    n'>=2L+(2L-1)(d-2),
    n>=2L+(2L-1)(d-1).

The case d=1 uses the already proved width threshold. If the selected
time is zero, j=0 and the residual is simply the time-zero center. If
the selected time is one, either j=0 or j=1; the same induction applies,
including a residual trajectory of zero duration. Empty centers cause
no exception. Hence the older noncritical theorem restricted to t>=2
is not being applied outside its stated range.

## 4. Unified scope and standalone readability

The stationary classification has at most one critical A and one critical
D site. Its q=0,1,2 cases exhaust all bases in the corollary. The q=0
coefficient 2L-1 implies the weaker common coefficient 2L-3; the frozen
q=1 and reviewed q=2 theorems supply that common coefficient directly.
The same case split gives conditional entry within three maps, the
short-width exclusion, and no compatible positive stationary-block
growth cycle. None of these assertions assumes every trajectory enters S.

For standalone reading, the final paper defines stationary-positive, v2,
critical sites, and outside S-depth before the theorem statements.
Section 7 explicitly resets its general hypothesis set and L=len(S). In
particular the q=2 formula L=ord_N(-2) is not a general q=0 premise:
when 5 divides N, the stationary root coordinate is not a unit and its
period can be smaller. The reviewed final paper incorporates these
clarifications and links the interval, finite-center, and padding premises.

## 5. Exact reviewed sources and preservation

The following SHA256 table binds the paper and the mathematical premises
and saved evidence used in this review. Read-only checks verified 106
source bindings across 77 distinct paths in six review reports and the
single-critical certificate, as well as that certificate's binding from
its validation report. No inherited source, historical test,
raw frontier, or producer was changed or rerun. The predecessor check
preserves all 2216 direct bindings across 2201 distinct non-overview paths.
The integration audit and integration checker are separate deliverables;
their final creation does not enter the mathematical deductions above.

| File | SHA256 |
| --- | --- |
| `docs/odd-pulse-completion-research-continuation.md` | `a5dfaf00a80f36e2b1514be619edd1a5263cb4e7458ecd79e882cb61272e2742` |
| `docs/auxiliary-stationary-rays.md` | `b979f50838b8b710d67a726af8649f0e495f04a4dc5d7e974fa650388063ec72` |
| `docs/odd-stationary-preimages.md` | `72321629faa78de141c82d49c3e061b860c00a83cd4c022fd594631cf6bc9dea` |
| `docs/odd-interval-pulses.md` | `0e38e2fe44cbe2b3535854394cbb3168b7f0a4a2daf6b5814ef1e69bd96f14c9` |
| `docs/odd-interval-centers.md` | `5bd16a2c42e441e725ada3cb71b1be78eef0e37534629c950e9d6a3318688e6e` |
| `docs/odd-single-critical-growth.md` | `24ef2d2936ea50b4e7e9d3d5ca0ade1d539d27484686640e28ce8e29e2a4fcc6` |
| `results/odd_single_critical_growth_validation.json` | `30017d59f6e9a3bd8a5ef1e5a3c785500fd7e3daf4d98ac9c5b603ec3b1d644a` |
| `docs/odd-two-critical-growth-completion.md` | `659a9ebeabda111ac899f7c3b7125549d90f0dc39fb3d37fd8b510463476b436` |
| `docs/odd-two-critical-growth-completion-review.md` | `27ab66ab69fc5f2e7a661ace8d8d9ae36039f5bed871364a113e691d901f00ed` |
| `results/odd_two_critical_growth_completion_validation.json` | `ecf2ebee5822ccdf21e8562e388454f03530191728962de2833f87c862e1ccb4` |
| `docs/odd-pulse-residual-research-continuation.md` | `0f6cbaaa9ed06a402cc1f7872588152abf9d47bea48ca886e09161b23259e842` |
| `docs/odd-pulse-adaptive-memory-half-character.md` | `13c0ee37de797a41323a313884554f2310695aad848a404cd0609202b45401f0` |
| `docs/odd-pulse-budget-memory-review-half.md` | `e4c4528fefc98d5f75e3a5540cf5840e22d6adca8fcfd008f1dee8093c5a235e` |
| `results/odd-pulse-budget-memory-review-half.json` | `61771af4165098feca6044b72eccec5d272f3b5ae2f68c46729c58e5cdc54032` |
| `docs/odd-pulse-residual-arithmetic.md` | `81b0d3c0b43ee4b69565f615265931f1883623f56569fafe3d94b708cd28c6cc` |
| `docs/odd-pulse-residual-arithmetic-review.md` | `eee646a1d58507768eb83a558487ccf5d0756bb838fe42d3fb382829f1cddf67` |
| `results/odd_pulse_residual_arithmetic_independent_review.json` | `f29b2a28e046bedc02558dbc2deaafca1a8281500b87b7c4e57432c8972a8722` |
| `docs/odd-pulse-residual-arithmetic-bridge-review.md` | `7320c878b4997f82e55bbdc8eaa77b275c93867b759ab1e42cab8ed633ded365` |
| `results/odd-pulse-residual-arithmetic-bridge-review.json` | `3e258f5cb783601b1da7bb69ad637e3ec517596e983c8268c8cf55094877d583` |
| `docs/odd-pulse-finite-arithmetic-even-orders.md` | `dfaac032c0c5631f71813a72f382faffb13930d5b2a697941f2586f6c92cfcea` |
| `docs/odd-pulse-finite-arithmetic-even-orders-review.md` | `e62c8ff5c3d2ae0098a15244892157c9e2b8275e74f74211972872e6edc5d566` |
| `results/odd_pulse_finite_arithmetic_even_orders.json` | `f504df8eec45709691d916bf81e2c8764b9e2a98d72ceb5df865551d85040d88` |
| `results/odd_pulse_finite_arithmetic_even_orders_independent_review.json` | `55c6af6e0c7b601613d30b33159322fbdbdf95affceff15f676dfda2f7f5f3f3` |
| `docs/odd-pulse-finite-cover-scan.md` | `28cd0e2d6d6861f789468fccbb51807fb7bcb88cfc2ffd457be57b8724905d78` |
| `results/odd-pulse-finite-cover-scan.json` | `a86d622c4d0e08dfcdcb15fc91531c4fe44e13f7fd781c36023276fbb70b577a` |
| `docs/odd-pulse-finite-cover-review.md` | `d945128c2c41e52f6057f7ea17378cb66c3c2629239efe6fad5d6de0889967ba` |
| `results/odd-pulse-finite-cover-review.json` | `844988ec1d35c74382c50dbae8512149f44d7b3624758561340332c7f1d88700` |
| `results/odd-pulse-finite-cover-phases.u16.gz` | `802397131369ed3a0942a84bab775e58b669e87c04ccc449be73741f351559da` |
| `results/residual_pulse_checkpoint_verification.json` | `b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84` |
