# Integration audit of complete pulse extinction and all-width growth

## Result and exact scope

The [standalone continuation](odd-pulse-completion-research-continuation.md)
closes complete first-site pulse extinction by J-1 for every
stationary-positive odd base b>=51 with two critical sites and
v2(b+5)=2. Both relative root parities and every earlier boundary history
are included. There is no remaining modulus or reference-order cutoff
within this class.

The proof partitions the class exhaustively. The frozen analytic theorem
covers N=2b+7>=2^28. A complete order-bounded classification covers
L=ord_N(-2)<=8004, with nine odd-root and 27 even-root moduli, without
a modulus ceiling. The remaining parameters satisfy N<2^28, L>=8012,
and N>24036. A complete finite sufficient-window cover over every
N=5 modulo sixteen in that size range succeeds except at seventeen
arithmetically inadmissible values. No failed sufficient-window test is
interpreted as a surviving pulse.

A stronger use of extinction removes every twofold predecessor of an
interval word with a first-site pulse. Together with the frozen local
exclusions it proves an unrestricted four-edge predecessor conclusion,
closes the actual finite-center boundary, and gives the all-width bound

    S-depth>=d>=1 => n>=2L+(2L-3)(d-1).

No source narrower than 2L ever acquires S. Conditional first entry takes
at most three maps; S cannot be lost and recovered. Compatible cycles
of positive stationary-block growth returns, including mixed block counts,
are excluded. These are statements about actual retained-width auxiliary
trajectories, derived through a necessary prefix relation and explicit
center closure, rather than an assumption that every prefix is realizable.

The paper also combines the two-critical theorem with the frozen
single-critical theorem and a zero-critical deduction. The resulting
growth bound covers every stationary-positive odd b>=51 with v2(b+5)=2.
In this broader statement L is the length of the stationary root word S;
the special two-critical formula L=ord_N(-2) is not assumed for the other
cases. With no critical site the stronger coefficient is 2L-1, and
conditional first entry takes at most one map, including the time-zero
case. The [paper review](odd-pulse-completion-paper-review.md) checks this
composition separately.

Other valuations and reference structures, nonstationary infinite
auxiliary trajectories, and connections to new ordinary Lychrel
constructions remain research tasks. No new ordinary Lychrel construction
follows from this continuation; earlier constructions elsewhere in the
repository remain valid.

## Frozen predecessor and file policy

The predecessor was verified before new work began:

    results/residual_pulse_checkpoint_verification.json
    b035d91c37a3b8cd2e457e98cc16d70472c735df47beb8e5c591257bc2c0df84

Its 2216 direct non-overview bindings span 2201 distinct paths. All remain
byte-identical. Including its manifest and the two mutable overviews,
the baseline inventory contains 2204 files. Only README.md and
docs/experiments.md change among inherited files. No historical proof,
certificate, producer, test, or report is rewritten.

The old exact-inventory checker is not the checker for an expanded
repository. Preservation uses its frozen manifest and the inherited
hash-checking routine. The new checker specifies all additions exactly.

## New evidence and independent reconstruction

| Package | Authored result | Independent review |
| --- | --- | --- |
| [Complete finite cover](odd-pulse-finite-cover-scan.md) | Exact integer F4 windows for all 16775714 moduli in the remaining size progression; full first-hit archive, benchmark, and archival controls | [Radial reconstruction](odd-pulse-finite-cover-review.md): independently expressed radial intervals, every phase and modulus, byte comparison of the entire witness stream, 144 endpoint controls, and 45 modular-power recomputations |
| [Even bounded orders](odd-pulse-finite-arithmetic-even-orders.md) | Complete gcd divisor reduction for every odd h<=2001; 27 qualifiers, 26 F4 witnesses, one centered-root witness, and exclusions of all seventeen cover failures | [Arithmetic reconstruction](odd-pulse-finite-arithmetic-even-orders-review.md): all 1001 gcds, 626 factorizations, 1052 candidate dispositions, direct first-return orders, independent radial windows, and either-parity composition |
| [All-width two-critical growth](odd-two-critical-growth-completion.md) | Unbounded implication from complete extinction E; complete necessary and actual finite-center language certificates for bases 887, 3327, and 4191 | [Growth reconstruction](odd-two-critical-growth-completion-review.md): independent iterative subset construction and raw equations, all 181033 saved DAG nodes, full proof review, and five rejected mutations |
| [Unified paper](odd-pulse-completion-research-continuation.md) | Composition of universal E with growth; explicit zero-critical deduction and the common valuation-two bound | [Paper review](odd-pulse-completion-paper-review.md): scope, theorem dependencies, zero-critical times zero and one, and retained-width interpretation |

The finite cover evaluates 246261907 even-phase points. It records
16775697 successes, seven size-guard failures, and ten phase-horizon
failures. The largest first sufficient start is 120, attained by three
moduli, and it certifies extinction by 124 in this residual range.
The sum of all successful first-hit phases is 492473576. These are
sufficient-window times, not first-empty raw frontier times.

The archive has 16775714 little-endian uint16 entries, zero for failure,
in ascending modulus order. It expands to 33551428 bytes with SHA-256

    4481c6b5a8f0f72bac2b12b5b6db970aaa61831ed7feb675eb21e1b304a2c3eb.

The compressed file is 402465 bytes. The independent producer matched
every byte of the expanded stream. The integration checker decompresses
it again and checks the hash, size, entire phase histogram, phase sum,
failure positions, and maximum-delay positions. It does not rerun the
full endpoint search. The retained smaller benchmark covers 64034 moduli,
with ten failures and maximum first hit 84.

The even-order divisor reduction is

    N divides gcd(4^h+1,3^(2h)+5^(2h)), L=4h, h odd.

It yields 5037 divisor incidences, 1052 congruence candidates, 431
exact-order candidates, 83 odd ratio logarithms, and 27 positive
qualifiers. The reviewer independently measures every candidate order by
first return, rather than importing the author's order tests. Combined
with the frozen odd-root list, all 36 bounded-order qualifiers are extinct;
21 lie below 24037. The smallest qualifying two-critical modulus is 1781,
or base 887. Its centered visit at phase 90 has memory bound 293 below
the required 439, yielding extinction by 91 before J-1=99.

Sixteen cover failures have gcd(N,30)>1. The remaining
617093=43*113*127 has odd local order seven modulo 43, contradicting
the required antipodal identity. Its global half-order and ratio
membership also fail independently. No qualifying failure remains.

The growth certificate contains 24 complete necessary exclusions and
12 actual short-source horizons. The reviewer reconstructs 51 necessary
and 30 finite pullbacks using 585884 subset states, 1290986 transitions,
and 109455 processed pair layers. Every free center digit and pair sum
is retained. These three finite bases check the certificate machinery;
the written all-base implication is not extrapolated from them.

The growth author and reviewer deliberately state their theorem
conditionally on E. Their frozen files remain unchanged. The independent
arithmetic closure establishes universal E, and the new paper composes
these premises. Likewise, creation-time scope fields in individual
reports remain accurate to their own roles: the cover review alone
does not claim to classify low even orders.

## Intermediate arguments and corrections retained

The finite-cover note retains the exact conversion between modular and
radial intervals, integer rounding, monotone size-guard stopping, safe
integer widths, and the bound t<=3998<=P-8. The independently written
radial implementation handles zero's antipode differently but equivalently:
neither zero nor N lies in its positive bands.

The even-order note retains the distinction between local F4 windows,
which allow either root parity, and the balanced encounter theorem,
which needs the odd-root coset identity. Exact global ratio membership
remains a separate classification condition; local sign tests alone do
not supply it.

The growth proof records why terminal parity alone leaves P_(1,1).
The new twofold predecessor exclusion removes that even-total interval
before the finite-center argument uses parity. It also records why
avoiding-language emptiness would not justify prepending stationary
self-edges, and why a width-(2L-1) source needs four horizons even though
conditional entry from a full-width source takes at most three maps.

The initial recursive certificate construction succeeded for base 887
but hit Python 3.12's separate C-recursion constraint on longer root
words. Raising Python and process stack limits did not resolve it.
Both new implementations use explicit iterative traversals; every
language and center alternative is retained, and frozen implementations
are unchanged.

The paper review checks that the zero-critical corollary includes times
zero and one directly. It does not apply an older time-t>=2 result
outside that theorem's range or import the two-critical order identity
into cases with different arithmetic.

## Inventory and reproduction

The six authored and independent evidence packages contribute 23 files.
The paper, its separate review, this audit, and the integration checker
give 27 new bound files. Including the new manifest there are 28 additions
and 2232 files, or 2231 excluding that manifest. The six reports and
certificate bind 88 source hashes. The paper review supplies an additional
source-hash table, checked separately by the integration checker.

The inherited 1254 tests and deltas [28,21,14,7] remain retained without
rerunning historical suites. A new broad bounded sufficient-window scan
was performed and independently reproduced over its entire domain.
New bounded-order arithmetic and finite-center language computations
were also independently reconstructed. No old raw census or historical
test suite was rerun. Integration checks the saved evidence and source
hashes without rerunning these new producers.

```sh
python3 -B scripts/check_complete_pulse_checkpoint.py --write
python3 -B scripts/check_complete_pulse_checkpoint.py
```

The first command records this checkpoint; the second checks the saved
manifest. Both validate exact inventory, frozen bindings, report scope,
archive structure, English text, local Markdown links, Python syntax,
JSON, and whitespace. The independent reconstructions are separately
reproducible when a fresh computation is desired:

```sh
python3 -B scripts/odd-pulse-finite-cover-review.py
python3 -B scripts/review_odd_pulse_finite_arithmetic_even_orders.py
python3 -B scripts/validate_odd_two_critical_growth_completion.py
```

The cover review records temporary compiler paths, so a fresh run can
change report bytes even when its mathematical result is identical.
Use the integration checker to verify the frozen checkpoint unchanged.
This is an exact computer-assisted theorem with independent mathematical
and programmatic reviews, not a proof-assistant formalization. The
broader Lychrel research goal remains active.
