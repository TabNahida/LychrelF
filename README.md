# LychrelF

An exact research toolkit for reverse-and-add dynamics in different integer
bases. The current priority is to build a collection of provable structures
in other bases, understand why they persist, and use decimal as a comparison.

For a canonical base-`b` representation, define
`T_b(n) = n + reverse_b(n)`. Reversed leading zeros have no numerical value.
The [two conventions](docs/positive-steps.md) differ only on palindromic
inputs. VanLandingham tests after the first addition, allowing an
initial palindrome. The original strict search includes time zero.
The native scanner accepts `--from-step 1` for the first convention
and defaults to `--from-step 0` for compatibility.

**Repository documentation, derivations, code comments, and experiment
records are written in English.** Important intermediate arguments,
assumptions, unsuccessful searches, and proof limitations belong in `docs/`.
Finite experiments are never promoted to infinite claims without a proof.

## Verified research supplement

The [release guide](docs/verified/README.md) links the Lean sources,
C++20 searches, independent Python checks, proof exports and logs.
It includes a [table of all attaining inputs](docs/verified/appendix-middle/README.md)
for the first twelve decimal palindrome-visit records. The underlying
research checkpoint is [da9da84](https://github.com/TabNahida/LychrelF/commit/da9da84de4bebf6241cdb3a88b85be5a00175b89).
Descriptions below of the earlier computational limits refer to that snapshot.

* In decimal, continue reverse-and-add after a palindrome. The earliest
  twelfth positive-time visit is at step 53. If time zero counts, it is at
  step 52. The [complete criterion](docs/verified/appendix-exact/README.md)
  characterizes every equality case.
* For every positive decimal input, the first `t` additions produce at
  most `(t+59)/7` palindromic outputs. See the [sharp additive constants](docs/verified/appendix-seventh/README.md)
  and [the restrictions on 196](docs/verified/appendix-orbit/README.md).
  Whether 196 ever reaches a palindrome remains open.
* The [single-step test](docs/verified/appendix-hit/README.md) treats
  every base and both conventions. The [period exclusions](docs/verified/appendix-frontier/README.md)
  apply only to the specified single-run model. In base four the
  [extended finite check](docs/verified/appendix-290/README.md) for 290
  covers 4,194,304 additions without deciding the strict minimum.

To restore and check the complete research package from this checkout
with Python 3.11 or later, run `python3 -I -B docs/verified/restore.py`.
This compares the saved material and its hashes. Instructions for
rerunning the independent proof kernels appear in the release guide.

## Ordinary Lychrel numbers

The decimal question for **196 remains open**. Here are direct positive
results in other bases. Every strict example also satisfies
the positive-time convention.

* The [least positive-time examples](docs/positive-steps.md) in bases
  two and four are 22 and 255 respectively, written in decimal.
  In base four $255=[3,3,3,3]_4$ is itself palindromic.
  The strict minimum there is **290 or 318**. The first 100,000
  additions from 290 give no palindrome and no infinite proof.
  For $b=2^m$, $m\ge1$, the maximal repdigit $b^\ell-1$,
  $\ell\ge1$, avoids positive-time palindromes exactly when
  $m\ge2$ and $\ell\ge4$. See the [Lean classification](formal/Repdigits.lean).

* In **base three**, the 63-trit integer `381698223879930462812214215217`
  (written here in decimal) reaches $W(5)$ after 55 additions. The
  [elementary proof](docs/ternary-lychrel.md) verifies
  $T_3^{20}W(k)=W(k+6)$ and a fixed mismatch at every phase.
  The [reverse search](docs/ordinary-ancestry.md) proves minimality
  among ancestors of this particular word, leaving global minimality open.
* In **bases three and six**, finite words over three symbols describe
  infinitely many mutually disjoint forward trajectories. The
  [base-six constructions](docs/base6-orbits.md) each return in
  twelve steps. The [Lean proof](formal/CodedLychrel.lean) treats
  ordinary integers, including the short ternary seed and separation
  of the two base-six families. At exact widths $86+2n$ and $112+2n$
  respectively, [certified list sizes](docs/formal-suite.md) give at least
  $1.136405^n/15$ and $1.618033^n$ disjoint trajectories.
  See [prior work and scope](docs/release-evidence.md).
* For **every $b=2^m$, $m\ge1$**, the [five-digit seed](docs/power-entrance.md)
  $s=b^4+b^3-2$ avoids palindromes forever. Its width at time $2+t$
  is exactly $7+\lfloor t/(m+1)\rfloor$. Its second iterate has
  $(3b^3-2b^2-3b+5)/3$ positive ancestors including itself. The least
  of these is $s$. The [Lean count](formal/PowerCount.lean) includes
  a duplicate-free enumeration and a membership equivalence. In fact,
  [the seven-digit target has no palindromic ancestor](docs/even-entrance.md)
  **if and only if** the base is a power of two. In decimal, the
  target 1,098,900 has exactly 921 positive ancestors including itself.
  All reach a palindrome within 13 additions.
* The [finite catalogue](results/ordinary_catalog.json) checks 231
  witnesses and selects one in each of **209 bases, 72 odd**. It combines
  200 one-run examples, six additional bases from the paired search
  (3, 6, 8, 9, 11, 16) and earlier examples in bases 2, 17 and 26.
  It also rechecks the earlier examples in 4 and 11. The
  [formal catalogue](docs/catalogue-lean.md) proves avoidance for
  every selected seed with both Lean and Nanoda replay. No discovery
  priority or global seed minimality is implied.

## The full inverse orbit of a seven-digit target

For $A_b=[1,0,b-1,b-2,b-1,0,0]_b$, continue iteration through
palindromes and include $A_b$ itself. [`FiveRoots.complete`](formal/FiveRoots.lean)
classifies every positive integer that reaches it, in every base
$b\ge2$. The description uses digit sums and integer equations.

* [Three- and four-digit inputs](docs/mersenne-ancestors.md)
  occur exactly for $b=2^k-1$, $k\ge2$. No shorter input occurs.
* [Five-digit classes](docs/five-chains.md) are disjoint chains.
  For $[u,v,w,p,q]_b$ the coordinate $(2b^2-1)(u+q)+b(v+p)+w$
  doubles on every five-to-five step on such a path. The
  [six-digit table](docs/six-ancestors.md) gives every larger
  strict predecessor. [Exact counts](docs/ancestor-counts.md)
  include closed forms on both sides of powers of two. An
  [independent audit](results/inverse_interval.json) compares
  23,066,610 classes in every base through 1,048,576.
* The [first positive palindrome](docs/entrance-times.md) on these
  paths, when present, occurs by step $\lceil\log_2 b\rceil+3$.
  Delays grow without bound over bases. In decimal the first
  positive time is exactly ten steps after arrival. The input
  27972 has first times 0 and 13 under the two conventions.
* All members avoid palindromes forever under the strict test
  exactly in power-of-two bases. For the positive-time test
  the necessary and sufficient condition is that $b$ is even
  and $A_b$ itself avoids palindromes forever.

~~~sh
python3 -B scripts/verify_ternary.py
python3 -B scripts/ordinary_catalog.py --base 3
python3 -B scripts/ordinary_catalog.py
~~~

The second command prints the exact seed as a list of digits, most
significant first. The third checks all returns and entrances, including
those in overlapping bases. The seed hash uses comma-separated decimal
digits with no spaces or final newline.

## Scope of the searches and bounds

* For two equally growing periodic blocks with arbitrary finite ends
  and center, the [period census](docs/paired-periods.md) gives minimum
  periods 20 in base three and 12 in base six. It excludes every such
  decimal period through 23. [Temporal graphs](docs/temporal-center.md)
  exclude strictly alternating overflows in base seven at every period,
  plus specific joint overflow and carry patterns in other bases.
  If both overflows and neutral-strip carries alternate, an
  [all-period congruence](docs/alternating-groups.md) excludes 199
  of the 256 base classes. The only odd class left is 9 modulo 256.
* For all positive trajectories, including ones that reach palindromes
  and continue, [two outer pairs](docs/two-pair-growth.md) give a
  length-growth lower bound $1/(2r+3)$ when $N=2^r$, $r\ge1$ and
  $8N^3-4N^2<b\le8N^3-3N^2$. The [Lean source](formal/EndpointGrowth.lean)
  proves finite-time inequalities. The [dyadic extension](docs/dyadic-growth.md)
  improves the one-pair bound for $2^{D-2}-2D+4$ bases with $D$ binary
  digits, $D\ge5$. [Local cycle means](docs/growth-means.md)
  give independent bounds in ten small bases.
* [Inserted closed walks](docs/paired-orbits.md) count disjoint
  trajectories. [Preimage counts](docs/paired-preimages.md) allow
  trajectories that meet. [Power-of-two preimages](docs/power-of-two-preimages.md)
  lead to exact [cut ranks](docs/atg-carry-cuts.md) and
  [approximation costs](docs/atg-entropy.md) in arithmetic tensor
  geometry, including [ordered digit pairs](docs/atg-digit-entropy.md).
  On the [five-digit ancestor tensor](docs/entrance-tensor.md), the
  natural cut has rank $b(b-1)$ in every even base. The paired cut has
  rank $m$ for $b=2^m$. At relative Frobenius error $1/2$ the minimum
  real ranks are at least $b^2/2$ and exactly 1 respectively.
  For the [six-digit tensor](docs/six-cuts.md), all ten balanced
  cuts have exact formulas. The natural and best paired cuts cost
  $\Theta(b^3)$ and $\Theta(b)$, even at half relative error.
  For literal orbit codes see [exact ranks](docs/orbit-tensor.md) and
  [spectral entropy](docs/orbit-entropy.md). These results concern
  specified membership tables. They give no general lower bound on
  search time.

Use the [native build and verification guide](docs/native-search.md)
to reproduce the computations. The [local packaging record](docs/submission-status.md)
distinguishes the current working tree from the earlier archived revision.

## One growing constant run in 200 bases

The [one-run catalogue](docs/ordinary-one-run-families.md) gives
infinite families of ordinary Lychrel integers in **200 distinct
bases**, including **68 odd bases**. For a short, standalone
proof, take the following digits in **base 4501** and insert k copies
of 1500 at the line break.

    35 3934 1457 3456 2966 1476 2942 1535
    1535 2942 1475 2965 3457 1457 3933 35

For every k>=0 the resulting W(k) satisfies T^8 W(k)=W(k+1).
Every phase has a fixed mismatch. See the [16-digit proof](docs/one-overflow-census.md#1-a-standalone-16-digit-example)
or a second [18-digit proof in base 9213](docs/one-run-period-three.md#1-an-18-digit-example-and-an-elementary-proof).

```sh
python3 -B scripts/one_run_catalog.py
python3 -B scripts/one_run_catalog.py 4501 --short
python3 -B scripts/lifted_orbit.py 608818487 0101
```

The mechanism has one constant middle run with finite ends at each
phase. The period counts individual additions. The least bases at
the first five attainable periods are

| Period | Least base | Proof |
| ---: | ---: | --- |
| 3 | 3,921 | [Optimal period and lengths](docs/one-overflow-ends.md) |
| 4 | 2,076 | [All 30 bases through 100,001](docs/period-four.md) |
| 5 | 1,634,662 | [Short-period minima](docs/short-period-minima.md) |
| 6 | 4 | [All returns through base 200](docs/short-period-minima.md) |
| 7 | 5,348,360,272 | [All growth rates and all finite widths](docs/period-seven.md) |

In [base 13](docs/base13-one-run.md) four two-parameter families attain
minimum period ten. In [base 197](docs/base197-one-run.md) arbitrary
binary words specify disjoint trajectories. Shorter verified entrances
have 101 and 369 digits respectively. The [multiplicity theorem](docs/one-run-multiplicity.md)
and [two sharper bounds](docs/odd-one-run-counts.md) count distinct
Lychrel integers, allowing trajectories to merge.

With exactly one digit of growth per return, the [least base over
all periods](docs/one-overflow-census.md) is 3921. A [lifted
congruence](docs/one-overflow-congruence.md) and two exact searches
give [148 period-three bases through one billion](docs/lifted-one-overflow.md).
The [complete languages](docs/lifted-languages.md) include 50 further
binary orbit codes across periods three, five and seven. At every
fixed period, the set of bases admitting one digit of growth has
[natural density zero](docs/one-overflow-density.md). Its infinitude
remains open.

A [second carry congruence](docs/one-run-transport.md) works for
arbitrary growth, including asymmetric carry events. The
[active-prime proof](docs/active-prime-density.md) gives density
zero for fixed $p>2g$ with $\gcd(g,2^{p-g}-1)=1$. The
[alternating obstruction](docs/one-run-alternating-obstruction.md)
and [arbitrary-width searches](docs/one-run-frontiers.md) require
period at least **48 in both base six and decimal** for this
mechanism. The exclusions leave larger periods and different
interiors open. No result here decides the status of 196 or asserts
literature priority.

## Earlier research and independent checkpoints

The [standalone research paper](docs/carry-structures-research-paper.md)
develops the foundational odd-base growth theorems and base-122 carry analysis
in one narrative, with definitions, proof dependencies, exact computations,
failed approaches, and open questions. The new
[research supplement](docs/carry-structures-research-supplement.md) adds
an infinite two-critical arithmetic family, an exact one-row pulse reduction,
and the completed period-ten classification. Both define their systems and
scope explicitly. The topic documents below retain the detailed certificates
and reproduction instructions.

The [ancestry and head-stability continuation](docs/odd-kernel-ancestry-and-head-stability-continuation.md)
proves a sharp ancestry ceiling for the compact unbounded-jump family:
three specified earliest-defect prefixes occur as first Q images but
never as second or later images, for every base in that family.
The proof enumerates all carry choices over unbounded affine domains;
it does not exclude other critical-entry intermediates or large jumps.

In base 19, any hypothetical infinite Q orbit eventually keeping head
16 must keep the full stationary block `(16,23,9)`. Exact stripping
reduces every hypothetical infinite orbit to a finite center with
infinitely many `000000` summary visits. Those visits eventually have
gaps at most 32 maps. An actual image with head 16 but lacking the block
must change head within 33 maps. Separately, the nonconstant second-pair
cycle `24 -> 25 -> 27 -> 32 -> 24` can be traversed consecutively at
most three full times, and a nine-digit actual witness attains three.
No infinite orbit or new ordinary Lychrel number is established.

The preceding [compatible-center continuation](docs/odd-kernel-compatible-center-continuation.md)
realizes all `3(ell+1)` projected critical-prefix intermediates on actual
two-map Q trajectories, using a single center digit. For
`nu=24r+9`, `b=5*2^nu-5`, an explicit source of width `2nu+5` gives
exact stationary-prefix lengths `0 -> 0 -> nu+2`. These actual-image
jumps are unbounded across bases, with initial width logarithmic in b;
no full stationary cycle is enumerated. Fixed-base unbounded jumps,
short-kernel ancestry and infinite survival are not asserted.

In every odd `b>=19`, a hypothetical infinite orbit with eventual
head `b-3` must eventually keep its second radial sum in
`[b+4,(3b-3)/2]` or `[(3b+7)/2,2b-6]`. A genuine finite base-19
trajectory traverses a nonconstant second-pair four-cycle twice,
so these scalar restrictions alone do not force the second pair to be stationary.

The preceding [head-drift continuation](docs/odd-kernel-dwell-provenance-continuation.md)
proves width-independent bounds on consecutive carry-summary states.
In every odd base `b>=11`, an actual Q image whose outside pair is
`b-2` has at most three further defined maps. In `b=16t+3`, any
hypothetical infinite finite-seed Q orbit must either visit summary
`000000` infinitely often or eventually keep head `b-3` and summary
`011011` forever. Neither alternative is yet excluded.

The two-predecessor relation still needs all thirty edges when considered
across bases: all occur at base 19, and the two previously missing edges
have uniform witnesses in every allowed base. A base-five critical-prefix
cycle also shows why individually realizable edges need not supply
compatible time evolution. The first twelve avoiding inverse layers at
bases 147 and 515 have acyclic unions, a bounded diagnostic only.
A uniform critical-prefix theorem also reduces the intermediate words
in any two-edge entry to exactly `3(ell+1)`, where ell counts the
preceding consecutive B/C reference classes. Each edge is separately
realizable; the compatible-center continuation above now proves their
compatibility along one two-map Q trajectory. Longer histories and
short-kernel reachability remain open.

The preceding [jump and provenance continuation](docs/odd-kernel-jump-provenance-continuation.md)
shows that actual short kernels can gain two stationary pairs at once:
base 147 K4(105) and base 515 K3(105) each jump from one matching pair
to three, after their prescribed graph horizons. An exact finite-center
block gate now checks simultaneous repairs with their actual tail carries.
Requiring one preceding Q step also sharpens the summary relation from
39 to 31 edges, each uniformly attained by a two-step witness.

A separate affine certificate proves eventual periodicity of fixed-horizon
early-event counts. For every `m=1 mod 8`, `m>=41473`, the complete K3
first-event counts through eight maps depend only on `m mod 64`;
nonendpoint infinite families first fail at map seven. None acquires
the first two reference pairs through that horizon. These results still
leave the full, base-dependent short-kernel return exclusion open.

The preceding [temporal-constraints continuation](docs/odd-kernel-temporal-constraints-continuation.md)
proves an exact set-valued successor relation for carry summaries in
every base `b=16t+3`, `t>=1`: Q outputs have six odd-width or seven
even-width summary classes, and several source classes force exact
successors or termination. Uniform affine witnesses establish all 44
permitted edges for arbitrary sources; the induced trajectory graph is
only a necessary containing graph.

An exact first-defect repair gate now requires a specific difference
of `(b-1)/2` and the actual tail carry, with critical phases blocking
one-pair repair. A separate sparse filter determines all early failures
and head acquisitions among K3 kernels using at most 3073 trajectories
through twelve maps, even in the displayed bases of over 30 decimal
digits. It also proves why a fixed early-failure horizon cannot uniformly
remove the arithmetic fixed label. These results do not yet exclude
short-kernel jumps or returns at their full graph horizons.

The preceding [center-interface continuation](docs/odd-center-interface-research-continuation.md)
replaces unresolved neutral chains by an exact six-bit summary of the
remaining center. There are exactly 16 realizable summaries in odd bases
`b=3 mod 4`, or 12 in `b=1 mod 4`, including the empty center. Their
spatial wrapping transformations form a 20-element monoid. A reviewed
implementation computes an exact output exterior from its source pairs
and the actual center summary, with no neutral guard.

An exact criterion now decides whether the last pair of a stationary
prefix survives: one first-addition carry suffices except at critical
phases, where a second carry is required. Explicit unbounded
counterexamples also show that any fixed exterior window, width, and
full center summary still fail to determine the next such state.
The specified short-kernel return-horizon question remains open.

The preceding [exterior-provenance continuation](docs/odd-exterior-provenance-research-continuation.md)
derives an exact local radial update: under explicit nonneutral carry
conditions, `k+1` input pairs determine `k` output pairs in every integer
base. A reviewed implementation distinguishes a certified transition,
a proved overflow, and unresolved interior dependence. Exact K3/K4
startup classifications preserve the actual inward carry constraints.

A base-515 kernel reaches five matching exterior pairs before losing
them at its entry horizons, refuting a time-uniform interpretation of
the preceding census. Explicit all-parameter counterexamples also rule
out a generic fixed-window quotient, even augmented by retained width
and the full residue modulo `b^2-1`. A new stationary-shell congruence
shows that this larger modulus gives exactly the preceding D4 target
restriction. The phase-sensitive graph-horizon question remains open.

The preceding [arithmetic center continuation](docs/odd-center-arithmetic-research-continuation.md)
proves that the three-digit center-return graph lies inside the affine
permutation `U=aT+(a-1)/3 mod m`, where `a=4^(2L) mod m`.
One certified missing edge per arithmetic orbit therefore excludes cycles.
Independent reconstruction needs only 65 witnesses for all 1145 centers
in base 2291, and 25 for all 1753 centers in base 3507.

A complete census of all seven qualifying single-critical valuation-three
bases up to 3507 checks 14311 mixed-width centers and finds every graph
empty. This gives all-width stationary-depth bounds in those bases; it
does not prove arbitrary auxiliary termination. A separate unbounded
carry calculation shows that, for `m=1 mod 8` and `m>=153`, testing the first six maps
removes exactly one of the `m` three-digit kernels. Independent reviews,
literal controls, and preserved source bindings accompany the results.
Universal graph acyclicity and ordinary Lychrel constructions remain open.

The preceding [finite-center research continuation](docs/odd-valuation-three-center-completion-research-continuation.md)
completes the exceptional **base 224691** case. Both possible first-entry
horizons from retained width 148307 are excluded by complete center
carry contradictions. The exact minimum initial entry width is therefore
**148308**. A fully specified source of that width first enters the
stationary word S after **exactly five** actual auxiliary maps, so the
conditional five-map bound is sharp for finite trajectories. Independent
reconstruction checks 1,483,100 digit-addition columns and 296,620 raw
carry boundary states.

The [growth completion theorem](docs/odd-valuation-three-exceptional-growth-completion.md)
gives the all-width bound `n>=148308+148303(d-1)` for any later outside
S-depth `d>=1`, and excludes compatible positive S-block growth cycles
in this base. This does not settle arbitrary auxiliary termination.
The [mixed-width center theorem](docs/odd-valuation-three-five-step-center-graph.md)
also derives the general D5 local residual family and a conditional
return graph on `2m-1` vertices, with edge duration `2L+target_width-source_width`.
The fixed-base exclusions make that graph empty in base 224691 without
enumerating its 224689 vertices. The
[current integration audit](docs/odd-valuation-three-center-completion-integration-audit.md)
records component reviews, composition review, and preserved evidence.
No new ordinary Lychrel construction follows from this continuation.

The preceding [five-row research continuation](docs/odd-valuation-three-five-row-research-continuation.md)
completes the necessary predecessor bound for **every stationary-positive,
one-critical odd base with `v2(b+5)=3`**: `Pre^5(P1)=empty`.
**Base 224691 is the unique fourth-predecessor exception.** Its complete
74,154-column witness starts at legal exterior roots; its fifth-row
product dies at relative boundary seven. The finite remainder covers
32 parameter classes and 12,723,312 state/domain records, complementing
the earlier unbounded theorem. Conditional first entry into S takes at
most five maps from width at least `2L`, and at most four in every
other base in this class. Loss followed by recovery is excluded.
The fifth-row bound was sharp for the necessary prefix relation;
the new finite-center continuation above establishes actual sharpness.

The [exact center filter](docs/odd-valuation-three-fourth-entry-center-filter.md)
reduces fourth-entry residuals to the m three-digit centers
`q_T=2T(b+1)+1`, T odd in `1..2m-1`. Under the four-row hypotheses,
the [finite return graph](docs/odd-valuation-three-center-return-reduction.md)
has a cycle exactly when some Q trajectory from a finite seed has
unbounded stationary depth. Acyclicity supplies an all-width depth
bound. All 73 vertices in base 147 give an empty graph; universal
acyclicity remains unproved. The exceptional base's additional fifth
entry horizon is now resolved by the finite-center continuation above.

For two-critical references, the [encounter theorem](docs/odd-valuation-three-two-critical-encounter.md)
proves first-site length-one two-row extinction for
`N>=2^36, L>772*sqrt(N)*(1+ln N)`, for every second interval length
at most three. The simpler conditions `N>=2^38, L>=N/16` cover
`N=6661^k, k=7 modulo 8`. Its independent review checks the actual
root timing, all-history memory, principal character contribution,
antipodal folding, and all four unsafe phases. A second-site reset
and general two-critical valuation-three growth theorem remain open.
The [preceding integration audit](docs/odd-valuation-three-five-row-integration-audit.md)
records source bindings, separate reviews, and the preserved baseline.
No new ordinary Lychrel construction follows from this continuation.

The preceding [uniform valuation-three continuation](docs/odd-valuation-three-uniform-research-continuation.md)
proves `Pre^4(P1)=empty` for every stationary-positive, single-critical
odd base with `v2(b+5)=3` and `b>=1572867`. Complete affine products
cover 32 residue classes over an unbounded parameter domain. Independent
reconstruction checks 238592 state/domain records; a terminal pending-digit
gap of at least 19 explains the final exclusion. Conditional first entry
into the stationary word takes at most four maps from retained width
at least `2L`, and loss followed by recovery is impossible. The remaining
width-`2L-1` boundary can enter only at time four through P1; its actual
finite-center language still needs to be determined.

The [formal-memory theorem](docs/odd-valuation-three-formal-memory.md)
proves `O(sqrt(N)*log(N)^2)` formal memory without antipodal symmetry.
Together with the reviewed exceptional correction, it bounds all earlier
legal histories on a nonrepeating usable first-site segment:
`N>=2^36` implies `|s_j|<(N-105)/36`. It does not prove inevitable
encounter with a fatal window. The `7021*2401^k` family also has exactly
balanced formal-memory cycles despite lacking antipodal symmetry.
The [earlier audit](docs/odd-valuation-three-uniform-integration-audit.md)
records the proof packages, independent reviews, and preserved baseline.

The earlier [selective valuation-three continuation](docs/odd-valuation-three-selective-research-continuation.md)
proves early P1 double-predecessor extinction for infinitely many members
of `N_k=7021*2401^k`. Its exact selection is
`179*N_k<=1024*(3*4^t)<=181*N_k` for an integer `t`. Irrational rotation
proves infinitely many selections; complete raw controls reach parameters
with 5707 binary digits without enumerating the entire stationary word.
For each selected base, the minimum initial stationary-entry width is
`2L`, and the all-width bound is `n>=2L+(2L-3)(d-1)`, with
`L=696*7^(4k)`. Its [independent end-to-end review](docs/odd-valuation-three-mantissa-composition-review.md)
now passes without source corrections. The new four-row theorem covers
every family member with `k>=1`, with conditional bound four; selected
members retain their stronger bound three and all-width result.

The base-3507 witness explicitly refutes universal double or triple
P1 extinction. Its fourth row instead dies from output-capacity gaps
124 and 563. A previously recorded unbounded four-row local survivor
rules out the fixed window ending at boundary 11. The new sufficiently
large-base theorem uses boundary 19. The finite-center boundary remains a target; the new finite-remainder
classification above resolves the smaller-base necessary-prefix question. No new ordinary
Lychrel construction follows from this continuation.

The preceding [higher-valuation continuation](docs/odd-higher-valuation-research-continuation.md)
advances the odd-base proof at `v2(b+5)=3`. It uniformly excludes the
first-site length-two double predecessor and length-three triple
predecessor, even with a later critical site. The remaining length-one
branch has an exact one-row reduction, an all-history memory bound,
and a narrower sufficient extinction window. The new selective result
above supplies usable visits for an infinite subfamily; universal
double-tail extinction is contradicted by the frozen base-3507 witness.

In **base 3507**, the exact minimum initial retained width that can
ever acquire the 696-pair stationary word is **1391**, attained after
four maps. This is one digit less than the word's width and disproves
extending the valuation-two threshold unchanged. The independently
verified all-width bound is `n>=1391+1388(d-1)`; compatible positive
stationary-block growth cycles are excluded in this base.

An infinite single-critical family `N=7^a*17^e*59^c` provides a new
arithmetic test class. The old wider extinction window has an explicit
unbounded local counterexample. On the family, a conditional A/C
extension-strip repair works for memory `|s|<=80`; its orbit-membership
exclusion fails at `s=-81`. These are auxiliary-Q results, with no new
ordinary Lychrel construction. The
[preceding audit](docs/odd-higher-valuation-integration-audit.md) binds
the detailed derivations, complete certificates, and independent reviews.

The preceding [complete pulse and growth continuation](docs/odd-pulse-completion-research-continuation.md)
proves **first-site pulse extinction for every stationary-positive odd
base `b>=51` with two critical sites and `v2(b+5)=2`**, without a
remaining modulus or reference-order cutoff. Both relative root parities
and every earlier boundary history are included.

The proof combines the analytic `N=2b+7>=2^28` theorem with an exact
finite cover and complete small orders. Two independent implementations
agree on every first-hit witness for 16,775,714 moduli below the cutoff.
All seventeen failures violate necessary qualification conditions. The
new even-root classification has 27 cases with `L=ord_N(-2)<=8004`,
completing 36 small-order cases together with the nine odd-root cases.
Every one has an extinction certificate.

The [all-width growth theorem](docs/odd-two-critical-growth-completion.md)
uses a stronger predecessor exclusion to close the finite-center gap.
For every base in this class, initial width `n` and outside stationary
depth `d>=1` satisfy `n>=2L+(2L-3)(d-1)`. No source narrower than `2L`
ever acquires the stationary word. First entry, if it occurs, takes at
most three maps; loss followed by recovery and compatible cycles of
positive stationary-block growth returns are excluded.

Together with the single-critical theorem and a zero-critical deduction,
the same growth bound covers **every stationary-positive odd `b>=51`
with `v2(b+5)=2`**. Here `L` means the length of the primitive stationary
root word `S`; the two-critical modular order formula is not assumed
for the other cases. With no critical site, the stronger coefficient
is `2L-1`, and conditional first entry takes at most one map.

The [valuation-two audit](docs/odd-pulse-completion-integration-audit.md) binds
the complete finite evidence, independent proof reviews, and all preserved
intermediate derivations. Other valuations and nonstationary auxiliary
trajectories remain open. No new ordinary Lychrel construction follows
from this continuation; earlier constructions elsewhere in the repository
remain valid.

The preceding [lower-cutoff and bounded-order continuation](docs/odd-pulse-residual-research-continuation.md)
proves **complete first-site pulse extinction for every qualifying
stationary-positive, two-critical, valuation-two odd-base reference with
`N=2b+7>=2^28`**, for either relative root parity and all earlier boundary
histories. This is a theorem in the necessary L-pair inverse-prefix
relation of retained-width auxiliary reverse-and-add. It gives the third
normalized reset and fourth avoiding-chain exclusion in that relation.

The cutoff improves by a factor of **65536** over the preceding `2^44`
theorem. The [memory proof](docs/odd-pulse-adaptive-memory-half-character.md)
combines unit-gap cancellation, odd time Fourier support, exact
half-character factorization, and weighted gap lengths. It controls every
earlier boundary history by `|s_t|<(N-105)/36`, allowing the balanced
encounter theorem to apply without a lower bound on the reference order
`L=ord_N(-2)`. The complete intermediate `2^30` proof is retained.

The [bounded-order classification](docs/odd-pulse-residual-arithmetic.md)
also finds exactly nine qualifying odd-root moduli with `L<=8004`,
without a modulus ceiling. All nine are extinct; independent inversion
reconstructs all 2440 raw edges and 2472 complete source/output sets.
The smallest qualifying odd-root order is 1284, attained only at
`N=57781`, and the smallest qualifying odd-root modulus is 6661.
The infinite family `N=109^a*4441^b`, `a,b>=1`, `a+2b=3 mod4`,
is covered for every member.

The [preceding integration audit](docs/odd-pulse-residual-integration-audit.md)
binds four authored packages, four independent reviews, and all preserved
intermediate arguments. Its remaining qualifying odd-root cases satisfied
`N<2^28` and `L>8004`, hence `L>=8012` and `N>24036`, after removing
previously proved families and cases. The new completion resolves these
cases, the smaller even-root cases, and the all-width stationary-growth
question in this reference class. Other reference classes and unrestricted
auxiliary termination remain separate.

The preceding [balanced orbit continuation](docs/odd-pulse-balanced-research-continuation.md)
proved the historical sufficient conditions `N>1280, N>=60L+328` for
odd roots and `N>=2^44` uniformly. The actual root condition `3K=5K`,
`K=<4>`, forces equal interval visit counts. An explicit integer potential
on a 386-state, 852-edge component rules out avoidance of a punctured
fatal region. Two independent graph reconstructions verify all inequalities;
a separate terminal-phase audit makes every resulting encounter usable.
The new memory bound strengthens its extinction cutoff while retaining
this arithmetic encounter and terminal argument.

The [longer-word analysis](docs/odd-pulse-longer-fatal-language.md) also
proves exponential decay of the complete limiting survivor language and
an exact finite-base count. Its unbounded nonqualifying survivor family
shows why long local words alone do not replace the actual root condition.
The [preceding integration audit](docs/odd-pulse-balanced-integration-audit.md)
binds the proof, integer certificate, independent reviews, and intermediate
arithmetic and paired-avoidance derivations. Its `2^44` conclusion remains
valid as a historical sufficient bound; the current uniform cutoff is
`2^28` as described above.

The preceding [arithmetic support and finite-word continuation](docs/odd-pulse-short-orbit-research-continuation.md)
adds four structural advances in the same qualifying odd-base prefix problem:

- On any fixed finite odd-prime support, every sufficiently large qualifying
  modulus has first-pulse extinction. The proof includes delayed order lifting
  at Wieferich primes and gives an explicit support-dependent cutoff.
- With lifting depth `w_p=v_p(2^(p-1)-1)`, the uniform conditions
  `e_p>=5w_p, N>=2^44` or `e_p>=3w_p, N>=2^72` also prove extinction,
  allowing the prime support to vary.
- Synchronized local phases exclude incompatible prime combinations and
  establish extinction for the complete family `N=8389^k`, positive
  `k=1 mod4`, including its previously validated finite first member.
- An exact clearance lemma transfers finite limiting fatal words to raw
  dynamics. A larger four-column region uses elapsed-time memory, retains
  all prior boundary history, and catches the earlier modulus-17 obstruction.

The new paired-avoidance family shows why two separately avoiding cosets
cannot replace the actual relation `3K=5K`. That family avoids the older
fixed-budget region but is caught by the new time-dependent one. The
[integration audit](docs/odd-pulse-short-orbit-integration-audit.md) binds
the four independent proof reviews and exact controls. Its missing general
encounter step is now supplied by the balanced orbit theorem above, with
finite-memory extinction under the stated size conditions.

The [conductor and antipodal continuation](docs/odd-pulse-conductor-research-continuation.md)
proves stronger first-pulse extinction results in the qualifying
stationary-positive, two-critical, valuation-two class, with `N=2b+7`
and `L=ord_N(-2)`:

- Every even-root instance with `N>=2^28` is extinct by J-1.
- Either root parity is covered when `N>=2^44` and `L>=N/1024`.
  More generally, `L>(200/3)sqrt(N)(1+ln N)+50/3` suffices at that cutoff.
- The odd-root family `N=6661^k` is covered for every positive
  `k=1 mod4`, including the archived finite case k=1 and the analytic
  cases k=5 and k=9.

The proof retains the primitive conductor to improve the formal-memory
bound to `8sqrt(N)(1+ln N)(2+ln N)+3`. A larger three-column fatal region
uses the exact seed residue modulo four; its antipodal symmetry removes
the time Fourier logarithm from the encounter bound. All prior boundary
histories are retained. Each extinction result gives the third normalized
reset and fourth avoiding-chain exclusion in the same necessary L-pair
prefix relation. The [integration audit](docs/odd-pulse-conductor-integration-audit.md)
binds the independently reviewed proofs and exact controls.

The short qualifying odd-root range left by this earlier checkpoint is
now covered at `N>=2^28`. Formal survivor languages, a signed-coset
packing bound, and failed finite-cover routes are preserved with their
missing arithmetic hypotheses explicit. These are auxiliary-prefix
results; they do not supply a new ordinary Lychrel construction or
unrestricted auxiliary termination.

The preceding [character and sparse-carry continuation](docs/odd-pulse-character-research-continuation.md)
proves **uniform first-pulse extinction for every qualifying even-root
instance with `N=2b+7>=2^96`**. It also proves extinction for either root
parity when `N>=2^128` and the reference order `L>=N/16`. In particular,
the latter covers the odd-root family `N=6661^k` for every `k>=13`,
`k=1 mod4`. These statements retain all prior exceptional carry histories
and imply the third normalized reset and fourth avoiding-chain exclusion
in the same necessary L-pair prefix relation.

The proof combines an explicit character bound for formal digit memory,
a uniform sublinear count of exceptional carries, and a global visit to
a three-column extinction interval. Independent-exponent arithmetic
families also extend the earlier `1781^k` theorem. Arbitrarily long odd-root
local raw windows can nevertheless match the exact formal memory with
zero correction; seed-to-window reachability remains separate from the
proved failure of survival through the required endpoint. The subsequent
lower-cutoff theorem resolves the short-order gap at `N>=2^28`; the complete
finite cover now resolves the smaller qualifying moduli. These results do not supply a new
ordinary Lychrel construction. The
[integration audit](docs/odd-pulse-character-integration-audit.md) records
the independent reviews, finite controls, and preserved source bindings.

The preceding [root-window research continuation](docs/odd-pulse-root-window-research-continuation.md)
proves **uniform first-pulse extinction** for every
`b=(1781^k-7)/2` with `k>=1` and `k=1 mod4`. Here `1781=13*137`.
An eight-state potential bounds every exceptional-carry history by
`|s_t|<=2t-3+4*floor((t-2)/3)`. At the mandatory even signed-root visit,
this is strictly below the memory needed to survive its preceding column
and root column. The [family theorem](docs/odd-pulse-family-extinction.md)
therefore proves the third normalized reset and excludes fourth avoiding
chains in the same necessary L-pair prefix relation for this infinite
family. The result does not give arbitrary auxiliary termination or a
new ordinary Lychrel construction. The lower-cutoff continuation above now
extends extinction to every qualifying N>=2^28, while preserving the
distinction between local compatibility and critical-seed reachability.

The [centered even-root criterion](docs/odd-pulse-centered-root-criterion.md)
also retains the exact formal digit count and the modulo-four memory class.
It proves extinction for all fourteen even-phase instances among the
nineteen archived small controls, including three missed by the absolute
linear bound. The analytic theorem above now covers all qualifying even
visits with `N>=2^28`; the finite completion now covers every smaller
qualifying instance as well.

The [memory and arithmetic continuation](docs/odd-pulse-memory-research-continuation.md)
extends the necessary integer lift through exceptional endpoints, proving
`|s_t|<=6t-11` and a frontier bound linear in elapsed phase. An exact
three-state occupancy atlas covers every boundary-free extinction mechanism.
Qualifying examples show that the earlier three-A/D criterion is not
necessarily encountered before extinction. A CRT counterexample proves
actual Q-root membership cannot be replaced by a separate positive critical
cycle. The remaining arithmetic is recast as a base-four digit sum on an
orbit required to contain 5 or 10. The
[signed-root visit lemma](docs/odd-pulse-root-visit-occupancy.md) guarantees
a root or complemented-root visit at relative phase `3<=t<=J-1` and
gives its exact boundary-free occupancy transitions. Its incoming
occupancy was left uncontrolled there. The two-column theorem resolves
the even-root short-period family above; the later balanced theorem
proved uniform extinction above its explicit cutoff. The finite completion
now closes every smaller qualifying case.

The new [scalar-memory paper](docs/odd-pulse-scalar-research-paper.md)
proves an exact scalar projection until the first outer boundary, a
16-row bound on that prefix, an arbitrarily long logarithmic transient,
and a sufficient three-column extinction interval. The complete
[derivations](docs/odd-pulse-logarithmic-transient.md) and
[independent review](docs/odd-pulse-scalar-transient-review.md) retain all
carry conditions. A scan of 12,499,994 base parameters found no qualifying
two-critical obstruction; its 141 selected controls and 26 large family
tails were independently replayed. The full scan remains single-producer
finite evidence. Its formerly open extinction and third-reset questions
are now settled throughout the qualifying class, including every smaller
modulus. Other reference classes remain separate research tasks.

The [prime-power family](docs/odd-prime-power-families.md)
`b=(1781^k-7)/2`, for every integer `k>=1`, is stationary-positive with
exactly two critical sites and root length `204*1781^(k-1)`. For every
positive `nu`, an explicit class of exponents gives infinitely many bases
with `v2(b+5)=nu`. Each has exactly `(nu+1)^2` classified intermediate
words, all realized by actual two-map finite auxiliary-Q trajectories.
Their minimum widths follow the existing center theorem. This supplies
unbounded two-critical families without asserting infinite survival.
The new extinction theorem applies precisely to its valuation-two exponent
class `k=1 mod4`.

The [odd interval-center theorem](docs/odd-interval-centers.md) now closes
every classified intermediate P in an actual two-map auxiliary-Q trajectory,
in every stationary-positive odd base `b=2m+1>5`. Its exact minimum initial
width is `2L+(m*sum(interval_lengths) mod2)`, where L is the stationary root
length. Every nonstationary pattern has a construction with first S entry
at time two. The explicit family `b=5*2^(24r+9)-5` therefore has actual
finite intermediate intervals of unbounded length, not just necessary
prefix paths.

The [all-width late-center construction](docs/odd-late-center-words.md)
gives actual first entry at time three at **every initial width `n>=2L+1`**
in every stationary-positive base `b=3*2^k-1`, `k>=4`. It extends the
[late-critical construction](docs/odd-late-critical.md) from one width to
all positive center lengths, using exact affine digit identities and
fixed-carry insertion loops. The prescribed terminal stack also has an
exact one-digit acceptance interval. An explicit infinite positive
subfamily is `k=360r+9`. This is an existence result, without a global
minimum-width claim. In [base 1535](docs/base1535-growth.md), the sharper all-time
theorem is `S-depth k>=1 => n>=720+717*(k-1)`; first-entry delay three is
sharp at every initial width `n>=720`. The base-1535 depth bound excludes
its stationary S-block growth cycles. These results concern finite Q
centers and do not decide arbitrary Q survival.

The [all-width single-critical growth theorem](docs/odd-single-critical-growth.md)
now proves `S-depth d>=1 => n>=2L+(2L-3)*(d-1)` for every initial width
in every stationary-positive odd base `b>=51` with exactly one critical
site and `v2(b+5)=2`. No source narrower than `2L` ever acquires S, and S
cannot be lost and then recovered. These facts exclude compatible positive
S-block growth cycles, including mixed block counts. The
[preceding depth theorem](docs/odd-single-critical-depth.md) supplies the
conditional three-map first-entry bound; the constructions above make it
sharp in the infinite subfamily `k=360r+9` at every width `n>=2L+1`.
The depth coefficient is not claimed optimal. Two critical sites, larger
valuations, and trajectories that never enter S remain separate questions.

For the two-critical valuation-two class, the
[enlarged reset theorem](docs/odd-two-critical-reset.md) now proves
`Pre^2(P_(0,2))` empty uniformly. Together with the first-site exclusions,
this leaves only the second-site length-one interval `(0,1)` in a possible
fourth avoiding chain. The remaining obligation was a reset of the third
row's normalized pending value. All carry bits may be left unrestricted
in the local exclusion. The new family theorem supplies this reset for
`1781^k`, `k=1 mod4`; the 19 earlier finite controls alone did not prove it.
The [pulse-memory reduction](docs/odd-pulse-memory.md) now isolates the
only earlier history that can obstruct it: a length-one first-site pulse.
An unbounded four-column calculation produces an eight-state seed, after
which the two-row inverse product reduces exactly to one carry row reading
two symbols per phase. Uniform extinction of that row is now proved for
the family above and remains open for general qualifying bases;
the 19 checked tails die 12 through 33 phases after the first site.
A separate [large-parameter exploration](docs/odd-prime-pulse-tail-observations.md)
observes extinction at 26 explicit prime-power parameters, including a
1090-bit base, without enumerating their root words. Its tails now have
independent complete raw replays in the scalar-memory and lifted-memory
packages above; these finite checks prove no uniform bound.

The [higher-valuation entry example](docs/odd-higher-valuation-entries.md)
shows why the valuation restriction matters: in base **3507**, an actual
source of width 1393 first acquires S at time **four**. Complete predecessor
products prove the matching conditional upper bound for every initial
width at least 1392 in this particular base. The result neither gives a
uniform bound for higher valuations nor proves an infinite finite-center
orbit.

In base 122, the [periodic-interface theorem](docs/base122-periodic-interfaces.md)
excludes **coordinatewise eventually periodic radial exteriors of every
period from one through nine**, for any hypothetical infinite broad
center orbit from a finite seed. Complete carry graphs force long
returning prefixes into more stationary padding than the finite seed's
nonincreasing padding rank allows. For sources in the exact image
language L with rank zero, the forbidden return radii are
`(4,4,4,4,30,13,9,6,8)`, respectively, at initial width at least twice
the radius. The later complete graphs below extend this exclusion through
period twelve; periods above twelve and aperiodic exteriors remain open.

The [base-122 carry normal form](docs/base122-carry-normal-form.md) gives
`y=242-r-r_next+123*(E-f)`, where `r=k+e-f`, on all 474,336 legal raw
columns. An outer temporal cycle of any positive period must lie in a
105-symbol graph with 400 carry-labelled arcs. This removes the need to
choose a period for the first spatial column; classifying all spatial
continuations remains open. An exact rank witness also excludes
nonconstant separable additive conservation laws valid on every raw
column. Restricted or context-dependent invariants remain possible.

The [lossless spatial normalization](docs/base122-spatial-normalization.md)
now removes the redundant high second-carry bit while retaining every
exceptional column. The 984 normalized states have 238,632 deterministic
transitions labelled by an input/output symbol pair. Every finite labelled
path has one or two raw lifts; every infinite labelled path has exactly one.
Complete normalized temporal graphs additionally excluded eventual exterior
periods **11 and 12**. The new [period-ten graph](docs/base122-period-ten.md)
closes the remaining gap: 176,588 vertices, 180,090 labelled edges, eight
live stationary vertices, and maximum dead rank 100. The proved period set
is now **1 through 12** for any hypothetical infinite broad orbit from a
finite seed. For rank-zero L sources the period-ten forbidden return radius
is 102, at initial width at least 204. The earlier capped scout remains an
unchanged historical record. Periods above twelve and aperiodic exteriors
remain open.
The path reconstruction holds at every temporal period, while the graph
classification and periodic-limit exclusions retain their stated finite set.

In base 122, [strict branch-density bounds](docs/base122-branch-density.md)
force every hypothetical infinite broad orbit starting in L with zero
U-padding rank and width at least eight to satisfy
`43/340 <= liminf narrow_frequency <= limsup narrow_frequency <= 47/54`.
Spatial lifts through six pairs exclude sustained extremal paths of the
previous recurrent graph. Neither a limiting frequency nor sharp endpoints
are asserted; a surviving mixed prefix cycle still needs actual centers.

The preceding [odd interval-pulse theorem](docs/odd-interval-pulses.md) classifies
the intermediate words in every complete necessary chain `W2->W1->S`
for all stationary-positive odd bases `b>5`, including `b=3 mod4`.
There are exactly `(v2(b+5)+1)^q` words, where `q<=2` counts critical
sites. Each is given by independent alternating intervals ending at those
sites, and differs from S in at most four symbols. The proof constructs
a necessary carry path for every intermediate; the center theorem above
supplies the additional actual finite closure.
An [explicit modular corollary](docs/experiments.md#an-explicit-family-with-unbounded-interval-length)
gives the infinite family `b=5*2^(24r+9)-5`, for integers `r>=0`, with
exactly `24r+10` such intermediate words and maximum alternating-height
interval length `24r+9`. This proves unboundedness of both quantities
in the necessary prefix relation, now with the actual realizations above.

In base 122, the [sharp transient bound](docs/base122-narrow-sharp.md)
improves the maximum consecutive narrow run from 26 to **24** for L,
rank-zero sources of width at least eight, with an actual attaining
center. The [ancestry and spatial refinement](docs/base122-ancestral-region.md)
reduces the eventual two-pair possibilities from 12,949 to 9,260. A
hypothetical infinite eligible orbit enters the new adaptive region by
map 25; mixed-branch cycles remain necessary candidates. A separate
delay theorem proves why increasing ancestry depth alone cannot further
refine a fixed number of exterior coordinates.

The [uniform odd finite-center theorem](docs/odd-finite-entry.md)
proves that, in every stationary-positive base `b=1 mod4` above five,
positive stationary depth k from initial width n requires
`n>=2L+(2L-2)(k-1)`, where L is the stationary root length. Actual first
entry takes at most two maps, and the exact short central boundary is
empty. This extends the earlier finite critical-base table to the whole
specified class and excludes its mixed stationary growth cycles.

In base 122, [the complete rank-zero prefix graph](docs/base122-rank-zero.md)
forces every hypothetical infinite orbit in its stated domain into a
404-class recurrent region within twenty maps. Thereafter branch runs
have lengths at most seven narrow maps or ten broad-only maps. The
[finite branch bounds](docs/base122-branch-runs.md) prove the sharp ten-map
broad-only bound already at width four, and retain a rank-one 95-map
narrow counterexample explaining the rank-zero hypothesis.
The earlier [padding-rank theorem](docs/base122-padding-rank.md) excludes
all selected positive mixed half-block cycles at every width, while
[exact ancestry](docs/base122-image-depths.md) excludes noncritical
coordinatewise eventual period-four limits. Mixed prefix-graph cycles
are still necessary candidates, with no infinite finite-center witness.

The [all-base stationary classification](docs/stationary-arithmetic-classification.md)
characterizes stationary radial rays of the compressed map P for every
base b>=2. Odd bases
have no stationary ray. An even base has one exactly when 3 is absent
from the signed powers of two modulo 2b+7. Every even base satisfying
this criterion has an arbitrary-center buffer losing at most one known
pair per map.
Besides the earlier b=4 modulo 6 family, this proves the infinite
progressions b=12 modulo 62 and b=18 modulo 86.

[Two-phase eventual buffers](docs/eventual-temporal-buffers.md) prove
arbitrarily long finite plateaus in bases **19,24,25,26,29,35**. Each
phase has a finite head and a periodic tail, and complete carry graphs
control the loss near an arbitrary finite center. Four new bases are
odd: exclusion of stationary rays does not imply bounded plateau
duration. For a base-nineteen growth return preserving its center,
a modular argument requires a return period divisible by 18.

The [exact base-nineteen center law](docs/nineteen-center-padding.md)
now holds for every positive tail count, every finite center, and every
legal exterior digit split. On its tail-preserving branch, complementing
the center gives the auxiliary map `Q(c)=s+R(s)+1`, where
`s=c+R(c)` must fit the original width. Its stationary padding block
`S=(16,23,9)` makes actual center growth returns repeatable at all
larger block counts. This lifts the eight earlier fixed-count transitions
to arbitrary tail counts. The new [growth obstruction](docs/auxiliary-growth-returns.md)
proves that if `Q^t(C)` begins `S^k`, with t>=2, the initial center
width is at least 6k. **No finite-width S growth cycle exists**, even
with mixed longer returns. Every such longer return factors into
six-map one-block returns. The proof uses exact inverse carry relations
and center stripping. A separate search of **107,868,377** radial inputs
records **6,332** edges, each independently replayed. This is not a
universal Q termination result or an exclusion of other growth words.

Stationary auxiliary Q rays are now classified in every base. In
[odd bases](docs/auxiliary-stationary-rays.md), a ray exists exactly when
5 is absent from signed powers of two modulo 2b+7. Every positive odd
base has a two-branch exact padding law and a one-pair-loss buffer.
In [even bases](docs/auxiliary-even-stationarity.md), repeatedly double
10 modulo 2b+7: first reaching +/-1 gives a critical-tail escape,
first reaching +/-3 gives an obstruction, and repetition without either
gives a root cycle with conditional padding. These are statements about
the auxiliary map, whose boundary carries differ from those of P.

The [exact image investigation](docs/auxiliary-image-restrictions.md)
constructs a 793-state residual automaton and proves an actual infinite
Q orbit in base four: the all-one word of width m maps to the all-one
word of width m+1. These values are palindromes. A separate
[embedding obstruction](docs/quaternary-auxiliary-embedding-obstruction.md)
proves that no fixed finite outer head of any finite temporal period
transports its complementary all-twos center orbit into P. Moving heads,
aperiodic exteriors, and other center orbits were outside that theorem.

The new [nonpalindromic defect construction](docs/quaternary-auxiliary-defects.md)
goes beyond the all-ones example: every retained base-four word
`010 1^m 031`, m>=0, has an infinite Q orbit with no palindromic term.
After two maps, the same finite asymmetric core returns with one extra
pair of exterior ones. An exact **41-state automaton** recognizes all
finite radial seeds satisfying `radial(Q^2(C))=(2)radial(C)`.
This classifies that growth equation, not every infinite Q orbit.
Its stationary exterior still meets the existing P embedding obstruction.

The [quaternary normalization theorem](docs/quaternary-auxiliary-normalization.md)
now proves that **infinite Q survival is decidable for every finite
base-four source**. Remove all exterior pairs of sum two and iterate
two Q maps at a time. On an infinite orbit the normalized width never
increases, so a finite normalized cycle must eventually repeat. For
some p>=1, an actual orbit term C then satisfies
`radial(Q^(2p)(C))=(2)^p radial(C)`; one further Q map gives literal
padding by p ones at each end. The proof combines a complete three-pair
carry graph, a forbidden image prefix, and exact short-center closure.
That theorem alone leaves p=1 unresolved; the all-period proof below
now supplies it. A complete census through width 12 checks 215,689 radial
sources, and a width-17 counterexample disproves a tempting short
transient bound. Both the theorem and these finite controls concern Q.

The [period exclusion theorem](docs/quaternary-period-exclusions.md)
now proves, at every finite width, `L_2=L_3=L_1`, where L_p is the
language satisfying `radial(Q^(2p)(C))=(2)^p radial(C)`. Consequently
the normalized cycle cannot have least period two or three. Complete
carry products with exact central closures prove the language
inclusions. The new [complete period-four proof](docs/quaternary-period-four.md)
extends this to `L_4=L_1`: its independently rebuilt product contains
1,094,574 states and 1,271,500 edges, with exact center closures at
every state. The subsequent [all-period collapse proof](docs/quaternary-period-collapse.md)
now settles the remaining periods: every normalized Q-squared cycle is
fixed, every infinite finite-seed Q orbit eventually enters the two-map
growth language L1, and Lp=L1 for every positive integer p. A closed
system of 26 recurrent interfaces retains source lookahead and both
carry rows; injective exact-center graphs exclude hidden temporal cycles
at every finite width. This classifies auxiliary Q growth and makes no
ordinary reverse-and-add existence claim.
An [exact normalized-image language](docs/quaternary-normalized-images.md)
now supplies a 234-state DFA for all radial `N(Q(C))` images. Every
accepted word W has a preimage of width `width(W)+5` producing three
exterior radial twos followed by W; the bound three is sharp. Two
literal transitions on genuine normalized-image sources rule out a
strict potential based only on their first three symbols. The all-period
proof uses full carry interfaces and exact central closure to resolve
the cycle problem despite that short-prefix obstruction.

The [temporal-limit theorem](docs/quaternary-temporal-limits.md)
strengthens the exterior obstruction. Every infinite base-four P orbit
stabilizes at each fixed radial depth, with a necessary limiting ray
formed from blocks `21 3^a 4`, possibly ending in infinitely many
threes. Its limit cannot contain `44`. Therefore **no infinite Q orbit
can be embedded after digit complementation behind uniformly bounded
radial heads**, even with aperiodic heads, bounded changes in head
length, or embedding only at infinitely many selected times. This
uses growing Q padding at every phase and two fixed P coordinates.
Unbounded moving heads and different encodings remain open. The
theorem does not prove existence or termination of a finite P orbit.

A [quantitative prefix potential](docs/quaternary-temporal-potential.md)
now bounds changes even on finite P trajectories. A radius-r prefix
changes at most A_r times, where A_1=3, A_2=7, A_3=9 and
`A_r=A_(r-1)+A_(r-3)+2`. Selected successful sources containing `44`
after heads of at most L pairs number at most
`A_(L+2)+max(0,2L+4-initial_width)`. Thus the largest head among N
complementary embedding observations must grow at least logarithmically.
The potential bounds changes, not elapsed waiting time, and still
permits sufficiently fast unbounded heads.

An [explicit fixed-head family](docs/auxiliary-head-embeddings.md)
proves `P(H[c])=H[Q(c)]` in every base `b=2*4^j-6`, j>=2, for every
finite center on the Q domain. The first bases are **26,122,506,2042**.
For `j=3 mod25`, a divisor argument modulo 251 also guarantees compatible
stationary P and Q rays. This supplies an exterior transport theorem;
an infinite Q center in one of those bases is still missing. A separate
ternary head proves that every finite Q orbit in base three completes
at most **eight** maps. The same investigation proves, in every base,
that adding one leading digit b-1 conjugates the raw core to the
critical-tail center map, with equivalent source domains. Infinite
finite-seed persistence for those maps is therefore the same open problem.

The [uniform odd-base theorem](docs/odd-noncritical-growth.md) extends
the earlier [49 certified cases](docs/odd-auxiliary-growth.md) to every
noncritical odd base with a stationary Q ray, including **all bases
b=9 modulo 10**. Writing H for signed powers of two modulo 2b+7, the
hypotheses are `5 not in H` and `3 not in 5H`. At any time t>=2,
`Q^t(C)` beginning with k copies of its stationary word S requires
initial width at least `2*len(S)*k`. The proof has no base, width,
time, or period cutoff and excludes mixed-length growth cycles too.
An exact integer-parameter elimination proves the carry invariant;
finite-base controls are separate evidence.

The [base-five delayed stripping theorem](docs/five-critical-growth.md)
handles the first critical exception. Its eight-pair word S satisfies
`S-depth(Q^t(C))<=1+max(0,floor((initial_width-14)/2))` at every
defined time. A complete 9,565-prefix predecessor basin, a strict rank
of at most 14 outside S, and an exact width-15 boundary check supply
the induction. A literal width-15 source reaches S after three maps,
disproving the old 16-digits-per-block bound; the new bound still
excludes all finite-width S growth cycles. General Q termination in
base five remains open.

The [critical odd extension](docs/critical-odd-growth.md) now handles
the remaining eight bases **51,65,75,113,141,147,173,185**. Exact
suffix-sharing automata represent their complete predecessor basins
and finite central boundaries in only 4,800 saved nodes. If S has L
pairs, a first-entry bound R and width threshold K give
`S-depth(Q^t(C))=k>=1 => initial_width>=K+(2L-R)*(k-1)`.
This closes the stationary S growth-cycle question for all 58 odd bases
through 201 that admit a stationary Q root word, including mixed block counts. It does not prove
general Q termination or a base-unbounded theorem for critical cases.
A width-71 base-51 source reaches S after six maps, genuinely refuting
the old 72-digits-per-block bound. A further producer-only scout finds
a base-767 exception to the usual two-map entry delay; that scout is
explicitly outside the independently certified eight-base result.

The [even-base investigation](docs/even-auxiliary-growth.md) supplies
the complete two-branch padding law for every stationary root return.
It excludes completely stationary selected radial words outside base
four and classifies eventual periodic pure repdigits, while leaving
finite center defects open. A base-34 counterexample disproves extending
the odd-base depth bound to all even roots. Searches of **71,240,161 Q**
and **21,666,835 critical-tail** radial inputs find no new growth cycles
outside the base-four controls in the declared ranges. The base-122
candidate of value 23 at retained width two fails after **1,236** Q maps, illustrating why surviving a
search cap is insufficient. All four investigations preserve intermediate
carry calculations, counterexamples, exact search scopes, and limits.

The [critical-head analysis](docs/critical-head-defects.md) gives all
three literal output branches, including both failures of the inner
critical domain. The outer Q always exists; its head is preserved
exactly on the inner domain. Complete image products prove backward
head persistence in bases **6 and 140**. An actual two-map orbit in
base **122**, of widths 35,36,37, disproves the same extension there.
This is late entry, not a demonstrated departure-and-reentry cycle.
Exact tail image languages force their literal digits and a residual
center of at least two digits. Preserving the head still leaves a
center map equivalent to the raw core.

The [quaternary core embedding](docs/quaternary-core-embedding.md)
shows that `Q0(X)=113 X 01` transports the raw core map exactly into the
plateau map. If the core has finite lifetime T, the wrapper survives between
T+1 and T+5; a central-domain failure gives exactly T+2. Thus the finite
center can retain the full original core persistence problem. Infinite
finite-seed plateau existence is equivalent to infinite raw or normalized
core existence in base four, with neither existence nor termination
settled by the reduction.

The [base-six center identities](docs/senary-center-dynamics.md) handle
both inner overflow branches of the full 24-pair temporal block. They
give a rigorous sufficient growth-cycle criterion: a directed cycle of
actual 48-map one-block center returns would produce an infinite plateau
from one finite seed. The exhaustive query through center width eight
finds no such edges. The document also preserves terminal-prefix bounds,
modular filters, and the context loss that blocked a moving-defect proof.

These packages contain English intermediate derivations, complete
certificates, independent checks, finite search scopes, and reproduction
commands. They do **not** prove a new ordinary Lychrel number. The
[experiment log](docs/experiments.md) records the integration checkpoint
and the distinction between arbitrary finite duration and one infinite
finite-seed orbit. The latest [full regression](results/spatial_reset_checkpoint_test_summary.json)
passes **1,254 tests**, binding 933 unchanged Python sources, 19 C++ sources,
and 741 result inputs. The [spatial-reset checkpoint](results/spatial_reset_checkpoint_verification.json)
preserves all 3,606 non-overview bindings of the preceding threshold
checkpoint. Its manifest includes 185 proof and research documents and
552 artifacts, and directly binds the complete audited input snapshot
for final rehashing.
The following earlier results remain valid and frozen.

The [stationary base-family theorem](docs/stationary-base-family.md)
extends radial buffers to **every base b congruent to four modulo six**.
An explicit carry permutation supplies K defined plateau maps from K
matching outer pairs, with an arbitrary finite center. Its root-cycle
length has an exact multiplicative-order formula. This sufficient
infinite progression does not classify all positive bases.

Base six now has a [three-phase buffer](docs/temporal-plateau-buffers.md):
three radial patterns of period 24 cycle under the map, losing at most
2, 2, and 3 known pairs. Thus 7r matching pairs guarantee at least 3r
maps. Complete necessary graphs exclude temporal periods one and two
in this ray architecture. The changing finite center remains a separate
obstacle to proving infinite survival of one finite seed.

The [quaternary defect theorem](docs/quaternary-buffer-fronts.md) proves
that every word `V_k=(001)^k 2 (312)^k` eventually exits its plateau.
For k>=7, its lifetime is between 3k and 9k-10. Exact radial padding and
a finite four-pair defect graph prove the upper bound for every k,
without extrapolating observed lifetimes. General finite-word plateau
termination in base four remains open.

The [stationary radial buffers](docs/stationary-plateau-buffers.md) prove
arbitrarily long finite last-digit-one plateaus in bases 4,10,12,16,18,22,28,34.
In base four, opposite digit sums repeating `2,1,4` preserve all but one
known pair at each map. Thus `(001)^k 2 (312)^k` completes at least 3k
compressed maps, with its leading zeros retained. The initial word grows
with k; no single finite seed is proved to survive forever. Complete
carry graphs classify stationary radial rays in bases three through 36.

The [even-base absorption theorem](docs/even-core-absorption.md) excludes
every normalized quaternary core cycle, at every width and period.
Any indefinitely surviving core orbit in base four would eventually
remain on a last-digit-one plateau forever, with increasing width.
An exact image-language obstruction proves this reduction, while a
six-edge carry table supplies an all-even-base absorption restriction.
Infinite quaternary plateaus and ordinary decimal Lychrel existence
remain open in this investigation.

The [core-descent theorem](docs/odd-core-descent.md) proves that every
finite-width orbit of the specified partial core map terminates in bases
three and five. From initial width n, at most 11(n+1) and 13(n+1) core
maps can succeed, respectively. The proof sharpens the all-width plateau
bounds to nine and eight, certifies mandatory padding at exits, and groups
the trajectory into bounded-length blocks that strictly decrease normalized
width. This excludes every normalized core cycle in these two bases.
It does not assert termination of ordinary reverse-and-add outside this
core architecture. The preceding [plateau proof](docs/plateau-boundary-termination.md)
remains frozen, with its earlier valid bounds of 17 and 14.

The [binary cycle analysis](docs/binary-waiting-periods.md) excludes
primitive normalized waiting period six at every width. Every cycle stays
within three adjacent widths and has an explicit minimum-width-dependent
period bound. Combined with the earlier period-four exclusion, any
remaining longer primitive period is at least eight. The universal
period-two classification remains open.

The [long-gap reinjection theorem](docs/binary-long-gap-reinjection.md)
proves that a completed binary return with at least 16 waiting loops
forces the next twenty-operation visible prefix to succeed. Its proof
combines a P1-image invariant, a compact three-wait padding certificate,
and the half-rate theorem. The zero-stripped output width is at most
the full input middle width plus 13 for every finite waiting count.
Palindrome avoidance and infinitely many completed returns remain open.

The [even direct-form classification](docs/suffix-even-factor-classification.md)
now characterizes every rational factorization for all even multipliers
and all shifts in positive nonsquare columns. Through suffix length eight,
every such factorization occurs on an already forbidden modulo-three
index progression. At greater lengths successful odd-root reductions give
explicit index bounds; no new seven-edge forms are excluded.

The [nonbinary inverse-language result](docs/plateau-backward-languages.md)
works in every base `b>=3`: each fixed finite plateau exit time is an exact
regular language. A universal six-state detector gives a 21-state NFA
upper bound for exit after one continuation. An explicit all-base family
shows why no fixed number of outer digit pairs can decide the next exit,
even when both inputs complete the current plateau step.

The [binary half-rate theorem](docs/binary-waiting-half-rate.md) proves
`p(W^g(M)) >= p(M)+floor((g-1)/2)` for every defined waiting prefix.
After stripping padding, width stays within the initial normalized width
plus two. Hence every infinite wait is eventually periodic after
normalization, and each finite middle's waiting fate is decidable with a
proved finite state bound. This concerns the waiting subsystem, not all
ordinary reverse-and-add trajectories; periods greater than two remain open.

The [exact recovery image](docs/binary-recovery-image.md) sharpens the
consecutive-return bounds to seven for zero waiting loops and 51 when
each waiting count is in `{0,1}`. Its 448-state DFA retains finite centers;
every completed-return middle is divisible by 24. Larger-gap exclusions
remain incomplete at their existing candidate budgets.

The [direct dyadic form theorem](docs/suffix-dyadic-form-irreducibility.md)
proves irreducibility over Q at every suffix length, fixed shift, and
power-of-two multiplier for positive nonsquare column discriminants.
This closes another proposed factorization route without excluding any
additional seven-edge form. All intermediate arguments, unsuccessful
routes, and scope limits are recorded in the linked English notes.

An earlier shell construction proves an infinite family of ordinary Lychrel
numbers in **base 4073906**. Its first seed has **1,583,958 base digits**,
stored completely as a compressed digit sequence. Four exact symbolic
identities prove that every family member continues forever through
nonpalindromic phases. The [family proof](docs/base4073906-shell-family.md)
and [independent review](docs/base4073906-shell-review.md) give the full
outer recursion, modular certificates, core words, and induction.
The base is new to this repository; no literature novelty or decimal
Lychrel proof is claimed.

The [all-base core classification](docs/terminal-core-centers.md) is
complete through width 17 for the specified four-half-step return.
It has no numerical base cutoff and finds fifteen bases, including
new bases 52866 and 4073906. The former fails the current outer-shell
criterion, so its core alone does not give an ordinary Lychrel family.
Streaming the final center queries completes the search within the
existing state and time limits; an independent carry enumeration
reconstructs every frontier and terminal query.

The next [carry-chain theorem](docs/dyadic-chain-acceleration.md) now
removes the digit thresholds from the 2-adic hierarchy. Its exact loop
length is `floor((v_2(8b^2+29b+38)-4)/2)`, with direct matrix jumps and
complete first-exit generation. The only center termination along that
entire repeated chain is a known binary even-center case. The
[all-exit analysis](docs/dyadic-exits.md) retains every carry choice;
arbitrary paths after those exits remain open.

The [five-edge suffix classification](docs/dyadic-five-suffixes.md)
now covers every hierarchy index and every base for all suffixes of at
most five edges. Exactly eight distinct binary fixed-width cores and
one known base-27026 core accept. Convex norm bounds cover most of the
18,253,611,008 five-edge word/parity assignments; exact
[packed support](docs/suffix-band-compression.md) retains all 537,699
remaining forms. Conic divisor targets and complete digit checks close
the classification without a base or index cap. The shorter
[four-edge proof](docs/dyadic-four-suffixes.md) remains frozen and
establishes the sharp five-edge minimum for nonbinary acceptance.
The packing proof also strengthens the all-length carry congruence to
`d+e=0 modulo 15`. The
[nondegeneracy theorem](docs/dyadic-suffix-nondegeneracy.md) removes the
remaining qualification: a telescoping carry potential forces the raw
conic constant to have exactly two factors of three at every suffix
length. Target finiteness still does not classify arbitrary suffixes.

The [universal primitive normalization](docs/suffix-primitive-conics.md)
now proves that every consecutive C-numerator triple has gcd one,
and every canonical raw conic has content exactly 225. A quadratic
normal form gives its primitive constant explicitly, always congruent
to one modulo three and divisible by 25. These are all-length results.

The [six-edge classification](docs/dyadic-six-suffixes.md) now closes
both norm regions for all bases and all legal hierarchy indices.
The [exact support](docs/suffix-six-support.md) represents all
4,672,924,418,048 affine word/parity assignments. Its 10,719,007
nonpositive forms reduce to 739 candidate parameter pairs; complete
modular orbits and full digit reconstruction settle all of them.
The complementary positive branch uses proved base bounds 96963 and
14529. Together with the shorter results, exactly **twelve binary
fixed-width cores and two known nonbinary cores**, in bases 27026 and
52866, accept through six suffix edges. This extends the classification;
it does not supply a new ordinary Lychrel family.

At seven edges, the [positive-norm branch](docs/dyadic-seven-numeric.md)
is complete over all legal indices and bases. Exact column extrema give
base bounds 111488 and 101770; 9289 legal pairs contain six positive-branch
acceptances, all binary. The bounded reconstruction adds nine binary
fixed-width cores to the earlier catalogue. Its first path merges occur
only at the terminal layer, where every incoming edge is checked.
An all-length first-edge congruence further reduces the primitive constant
to `25600*(12r^2-27ru+18u^2-A_k)`.

The complementary [seven-edge support](docs/suffix-seven-support.md)
contains exactly 205,459,104 affine forms. Prefix-lattice compression and
eight exhaustive odd-case assignment classes keep each packed frontier
within the existing 32 MiB cap. An independent transposed computation
compares every support bit. The new
[split-column index theorem](docs/suffix-split-index-bounds.md) uses Lucas
factorization and positive norms to exclude all 48 rationally split columns,
containing 1,400,796 forms, at every index and base. Its maximum index 47
is derived, not imposed. The other 204,058,308 forms remain unresolved;
the full all-base suffix classification still stops at six edges.

The [odd-multiplier obstruction](docs/suffix-odd-multiplier-obstruction.md)
now closes one proposed extension of the split theorem: for suffix lengths
two through eight, every rational linear factor from unshifted odd Lucas
multiplication with multiplier `ell>=3` is redundant. It either returns to a
split column or applies only to an index class already forbidden modulo three.
The first unshifted odd-center doubling substitution `t=2s` adds no nonsplit
factor either. The [shifted scalar theorem](docs/suffix-shifted-factor-obstruction.md)
now rules out rational linear factors at every suffix length and shift:
all covered nonsplit eliminants have only even-degree irreducible factors.
The precise exception is the unshifted odd-U substitution. No additional
forms are excluded; higher-degree and other-coordinate factorizations remain open.

The [index-isometry theorem](docs/dyadic-index-isometry.md) proves
`v_3(C_m-C_n)=v_3(m-n)` for all distinct integer indices of every genuine
fixed suffix. A target occurs at most once, so an exact negative anchor
excludes every nonnegative hit. A reusable modular lifting algorithm
finds the unique possible index class at each precision; compatible
finite residues alone do not prove an ordinary integer hit.

An [exact binary middle recurrence](docs/binary-return-compatibility.md)
also connects local carry walks to actual integers. A finite trajectory
realizes a complete local return and later has a normalized return whose
zero-buffer depth decreases from 17 to 15. Thus unconditional per-return
monotonic depth cannot supply an infinite proof. Neither this finite
realization nor its 4,096-step nonpalindrome control proves a new Lychrel
number.

An [all-middle-length obstruction](docs/binary-middle-recurrence.md)
now proves that the specific prescribed width-seven, 24-step return
cannot repeat more than 29 consecutive times for any finite middle.
Complete inward carry relations and weighted SCC condensation account
for transient paths as well as recurrent ones. Changing gaps or other
carry assignments remain open.
Combining this certificate with the earlier minimum-middle result
sharpens the bound to **28**; the additional dependency and deduction
are recorded in the [experiment log](docs/experiments.md).

The [joint diagonal theorem](docs/joint-core-diagonals.md) excludes every
positive equal pair of early and terminal insertions, n=m>0, on the
base-52866 backbone. An explicit polynomial Bezout identity, complete
modular orbits, and 3-adic lifting leave only the known origin. The
[fixed-offset theorem](docs/joint-core-offsets.md) extends the finite
divisor reduction to every offset in both directions: a complete
modulo-17 coefficient cycle proves the resultant is always nonzero.
The [projection-factor theorem](docs/joint-offset-resultants.md) then
reduces the bound to a positive quadratic sequence in the offset,
removing extraneous cubic factors without dividing by nonunits.
The [offset arithmetic theorem](docs/joint-offset-arithmetic.md)
adds prime-splitting restrictions and conditional five-adic bounds,
and fully excludes both directions through offset twelve. Any
additional joint acceptance then requires `n,m>=3` and `|n-m|>=13`, together
with the inherited residue conditions. Two uniquely lifting classes
prove that the quadratic bound's five-adic valuation is unbounded;
this concerns a different quantity from the conditional bounds on C.
An exact negative-index anchor explains why one C-only sieve cannot
close, while the joint C,D condition eliminates that target.

The [all-depth joint five-adic theorem](docs/joint-five-adic-centers.md)
replaces the conditional coefficient bounds with an exact formula.
A unique five-adic pair `(n*,m*)` controls common divisibility at every
depth: `v5(gcd(C,D))=min(v5(n-n*)+1,v5(n+m-n*-m*))`. Identifying its
offset with the appropriate quadratic root sharpens the necessary
all-offset divisor bound to **C divides 5V_h**. The maximum common
valuation on each offset is finite and attained; arbitrary offsets
still have no complete integer-center classification.

The [joint annihilator theorem](docs/joint-torus-annihilators.md) adds
sixteen prime obstructions valid for every pair of insertion indices.
A determinant line intersects a norm conic in two points, leaving at
most four joint candidates; exact generator power tests exclude even
55-bit prime factors without enumerating their recurrence orbits.
This closes both directions of offsets 13 through 16 and raises the
necessary separation to **`|n-m|>=17`**. Recursive primality certificates,
complete signed targets, and closed modular orbits make these exclusions
exact; the remaining quadrant is unclassified.

The [joint quadratic-character theorem](docs/joint-galois-characters.md)
now identifies a fixed sufficient prime exclusion test with exact natural
prime density **25/32**. Four independent square classes give a degree-32
Galois extension; Chebotarev turns its conjugacy-class count into the density.
The exact test cannot be described by residue classes for any fixed modulus.
This classifies that particular filter, not all forbidden primes, and adds
no complete offset exclusions beyond sixteen.

The [two-coordinate square-lift theorem](docs/joint-torus-square-lifts.md)
strengthens that filter to exact rejection density **213/256**, an increase
of 13/256. Requiring both candidate coordinates to be squares produces a
degree-256 Galois extension with two dihedral actions sharing one reflection.
Relative norms prove the additional radicals independent even over the
earlier fields. This remains a sufficient prime obstruction, not a complete
classification of forbidden primes or integer centers.

The [variable binary return analysis](docs/binary-variable-returns.md)
proves a limitation of inward finite-boundary graphs: each depth r
retains a zero-state self-loop whenever the gap k is at least 2r.
Exact finite-width gap languages are also saved. These relaxed local
self-loops do not establish a compatible infinite integer trajectory.

The [actual binary waiting analysis](docs/binary-waiting-loops.md)
supplies finite middles that wait forever through a proved two-phase
family. It recovers an existing binary shell and disproves universal
termination of actual waits. Exact padding preserves waiting domains
and exit times. Every reset permits visible exterior recovery, while
one padding pair guarantees the prescribed final carry. These results
do not establish infinitely many completed variable returns.

The [complete two-cycle language](docs/binary-waiting-attractor.md) recognizes
every normalized middle satisfying `W^2(M)=E(M)` with a minimal 48-state
partial DFA. Two independent seven-pair loops give at least `2^r` distinct
normalized cycles with a member of width `14r+3`. This supplies a reusable
regular target for infinite waits, without classifying longer cycles or
every infinite orbit.

The [completed-return interface](docs/binary-completed-returns.md)
now describes actual core escape, reset, recovery, and reinjection.
Thirteen prefix steps allow either high carry with the same visible
exterior. An explicit nonpalindromic 24-addition return changes the
old prescribed carry word, so its finite repetition bound does not
automatically apply to all visible returns. Waiting padding also
fails to preserve the full reinjection domain. Infinite completed
returns remain an open problem for the exact interface.

The [flexible-return obstruction](docs/binary-flexible-returns.md)
retains every compatible carry and allows the waiting count to change
at every return. Its original bounds of 30 and 471 are now sharpened by
the [guarded-return theorem](docs/binary-guarded-return-bounds.md) to **9**
consecutive zero-wait returns and **57** when waiting counts are chosen
arbitrarily from `{0,1}`. Three zero guards and component-specific lifted
path budgets give the improvement without increasing graph widths or
candidate caps. Every block of 58 completed returns must therefore contain
a waiting count at least two. Larger-gap returns remain open.

An [arbitrary-gap carry-language theorem](docs/binary-return-carry-language.md)
now restricts every infinite completed-return sequence from its third
return onward to prefix carries `0^7 1^10 h 1 0` and recovery carries
`1100`. The new all-gap padding and zero-guard theorems force h=1, removing
the remaining ambiguity on that tail. The complete
64-state boundary relation covers every finite gap using transitive
closure. It supplies a necessary condition on actual returns. The
fixed-gap-two probe remains incomplete at its unchanged 1000-candidate
cap, and infinite actual reinjection remains unresolved.

The [actual reinjection analysis](docs/binary-reinjection-structure.md)
proves that every completed return outputs a middle divisible by three,
and supplies a necessary and sufficient finite-center test for either
prefix template. A temporal carry path must pass this growing-center
calculation to represent an actual integer. Its initial capped graph is
superseded for guarded inputs by an
[all-width zero-guard theorem](docs/binary-zero-guard-prefix.md): starting
from `000 W 000`, success through phase 16 forces carry 17 to be one.
Complement conjugacy reduces the question to a complete 285-state graph;
every finite center rejects the carry-zero attempt.

The [short-wait padding theorem](docs/binary-short-wait-padding.md) proves
that every completed return with zero, one, two, or three waits supplies
those three zero pairs, at every input width. Exact dead-leaf pruning closes
the four graphs, and an independent bit-column validator checks every omitted
target. The retained-state cap is explicitly distinct from the earlier raw
discovery cap. The proposed four-phase language closure is now
[disproved by an exact output-language counterexample](docs/binary-output-language.md)
from a 21-bit input. A complete 429-state image automaton and twelve exact
preimage nonmembership checks certify the failure. The example enters a
different proved infinite-wait cycle, so it does not refute padding after
finite resets.

The [exact backward-padding theorem](docs/binary-backward-padding.md) now
proves three zero guards after **every finite waiting count**. The bad
reset-source automata have 28, 111, and 251 states after zero, one, and two
waiting preimages; the third preimage is empty. This universal last-three
waits result, plus three short-gap intersections with the exact prefix
image, resolves the arbitrary-gap padding question and forces carry 17
one on every following successful prefix.

The [waiting absorption theorem](docs/binary-waiting-absorption.md) separately
proves that every three successful waits gain an `E(M)=1 M 0` pair.
Combining both results, a completed visible return with g waits has at least
`max(3,floor(g/3)+2)` zero guards. The underlying sixteen-state carry proof
and padding-domain induction hold at every finite width and waiting count.
Infinitely many actual completed returns remain unresolved.

## Research notes

- [Exact backward padding for arbitrary finite waits](docs/binary-backward-padding.md):
  a universal three-wait recovery theorem, exact preimage automata, sharpness,
  and all-gap guards after the original prefix image.
- [Universal waiting absorption](docs/binary-waiting-absorption.md):
  a sixteen-state proof, padding growth under arbitrary waits, quantitative
  reset guards, and an exact counterexample to a stronger image invariant.
- [Complete binary two-cycle waiting language](docs/binary-waiting-attractor.md):
  a minimal 48-state partial DFA and an exponentially branching family.
- [Shifted Lucas scalar-factor obstruction](docs/suffix-shifted-factor-obstruction.md):
  every covered root field retains the nonsplit quadratic field, forcing
  even-degree irreducible factors at all lengths, multipliers, and shifts.
- [Exact binary output languages](docs/binary-output-language.md):
  a complete 429-state image automaton, finite-center preimage decisions,
  and a counterexample to the proposed four-phase closure.
- [Guarded binary return bounds](docs/binary-guarded-return-bounds.md):
  bounds nine and 57, complete restricted graphs, and parent-specific
  component budgets including transients and short initial middles.
- [Both torus square conditions](docs/joint-torus-square-lifts.md):
  a degree-256 extension, coupled dihedral actions, and exact necessary-filter
  rejection density 213/256 without extending any offset search.
- [Unshifted odd-multiplier obstruction](docs/suffix-odd-multiplier-obstruction.md):
  a proof that the rational-root route adds no new exclusions at lengths
  two through eight, and precisely scoped length-nine algebraic leads.
- [All-length split-column index bounds](docs/suffix-split-index-bounds.md):
  Lucas factorizations, positive norm growth, and complete exclusion of
  1,400,796 seven-edge forms without an assumed index cutoff.
- [Joint Galois character obstruction](docs/joint-galois-characters.md):
  exact prime density 25/32 for a uniform sufficient filter, its degree-32
  field, and the impossibility of a fixed-modulus classification of this test.
- [All-width binary zero guards](docs/binary-zero-guard-prefix.md):
  complement reduction, an endpoint invariant, and a complete finite-center
  obstruction forcing carry 17 one after a guarded prefix.
- [All-width short-wait padding](docs/binary-short-wait-padding.md):
  complete proofs for waiting counts zero through three, sound leaf pruning,
  and the original four-phase closure proposal, now disproved by the exact
  output-language result. The backward theorem now settles arbitrary finite gaps.
- [Seven-edge positive branch and first-edge lattice](docs/dyadic-seven-numeric.md):
  all-length primitive reduction, exact column extrema, complete bounded
  reconstruction, and terminal-merge coverage.
- [Seven-edge nonpositive support](docs/suffix-seven-support.md):
  prefix-lattice compression, eight exhaustive assignment classes, and
  independent comparison of all 205459104 supported forms.
- [Uniform joint prime obstructions](docs/joint-torus-annihilators.md):
  complete algebraic candidates, generator annihilators, and all-index
  exclusions for both directions of offsets thirteen through sixteen.
- [Actual binary reinjection structure](docs/binary-reinjection-structure.md):
  a residue invariant, an exact finite-center criterion, bounded padding
  observations, and a documented incomplete temporal graph.
- [Arbitrary-gap binary carry language](docs/binary-return-carry-language.md):
  complete finite-star closure, a seven-state boundary intersection,
  two necessary prefix templates, and an explicitly incomplete gap-two frontier.
- [Six-edge streamed conic reduction](docs/suffix-six-conics.md):
  signed targets, exact anchors, closed orbits, independent quadratic-root
  factor sieving, and exhaustive candidate reconstruction inputs.
- [Six-edge suffix classification](docs/dyadic-six-suffixes.md):
  complete all-base and all-index closure, twelve distinct binary cores,
  and the known cores in bases 27026 and 52866.
- [Positive-norm six-edge closure](docs/dyadic-six-numeric.md):
  every legal parameter pair in the proved bounded branch and complete
  original-column digit checks.
- [All-depth joint five-adic centers](docs/joint-five-adic-centers.md):
  a unique normalized root, exact common valuations and offset maxima,
  and the uniform necessary divisor bound C divides 5V_h.
- [Universal primitive suffix conics](docs/suffix-primitive-conics.md):
  all-length coprimality, exact content, and a quadratic normal form for
  the nonzero arithmetic target constant.
- [Six-edge exact support and extrema](docs/suffix-six-support.md):
  compact complete Boolean bands, exact scalar counts and attainable
  extrema and stronger norm bounds, used by the six-edge classification.
- [Joint offset arithmetic](docs/joint-offset-arithmetic.md):
  splitting restrictions, conditional coefficient valuations, two
  all-level five-adic branches, and eight further infinite-line exclusions.
- [Flexible binary returns](docs/binary-flexible-returns.md):
  all compatible carries and arbitrary zero/one waiting choices,
  complete recurrent graphs, and transient-aware finite bounds.
- [Five-edge suffix classification](docs/dyadic-five-suffixes.md):
  complete all-base and all-index decisions using convex envelopes,
  exact band support, closed recurrence orbits, and full digit checks.
- [Packed suffix bands](docs/suffix-band-compression.md): exact
  multiplicities in integral lattice coordinates and an all-length
  modulo-fifteen carry-potential theorem.
- [Joint projection factors](docs/joint-offset-resultants.md): a smaller
  all-offset divisor bound and twelve further entire-line exclusions.
- [Actual completed binary returns](docs/binary-completed-returns.md):
  necessary-and-sufficient core reinjection arithmetic, free visible
  carries, and counterexamples to transferring fixed-carry or padding
  arguments to the broader return map.
- [Four-edge suffix classification](docs/dyadic-four-suffixes.md): an
  all-base, all-index classification and a sharp five-edge minimum for
  nonbinary acceptance in the specified branch.
- [Universal index isometry](docs/dyadic-index-isometry.md): exact
  3-adic distances, uniqueness across signed indices, and modular
  target-index lifting with explicit limitations.
- [All fixed joint offsets](docs/joint-core-offsets.md): nondegenerate
  elimination for every offset, and complete exclusions at distances
  one and two from the diagonal.
- [Actual infinite binary waits](docs/binary-waiting-loops.md): exact
  families, padding conjugacy, reset/recovery compatibility, and a
  complete classification of initial middles through width twelve.
- [Fixed-suffix nondegeneracy](docs/dyadic-suffix-nondegeneracy.md): an
  all-length carry-potential proof that every genuine suffix has a
  nonzero conic constant and a finite signed odd-divisor target list.
- [Joint diagonal exclusion](docs/joint-core-diagonals.md): a uniform
  polynomial divisor bound and exact lifting exclude all n=m>0.
- [Variable binary returns](docs/binary-variable-returns.md): complete
  bounded-width gap languages and an all-width projection barrier to
  excluding arbitrary gaps using the current inward approximation.
- [All-index short suffixes](docs/dyadic-short-suffixes.md): complete
  two-edge classification, a universal odd numerator and conic reduction,
  and negative-index anchors for all-index lifting exclusions.
- [Joint core insertions](docs/joint-core-insertions.md): all repetitions
  excluded on the slices m=1, m=2, and n=2, with a nondegenerate evolving
  determinant and norm for every early insertion count.
- [Binary middle recurrence](docs/binary-middle-recurrence.md): a bound
  of 29 consecutive copies of one prescribed return, uniformly over all
  finite middle lengths; longer variable-control paths remain open.
- [Dyadic chain acceleration](docs/dyadic-chain-acceleration.md): a full
  quadratic invariant, exact stopping times and jumps, all first exits,
  and an all-index classification of centers on the repeated branch.
- [All dyadic exits](docs/dyadic-exits.md): sixteen exact symbolic edge
  families at every hierarchy level and complete bounded suffix controls.
- [New-core excursions](docs/new_core_excursions.md): all positive
  single-loop insertions on the new-base induced backbones reject;
  a two-anchor recurrence excludes the entire `n=1 mod3` strip.
- [Binary middle compatibility](docs/binary-return-compatibility.md):
  exact finite realization, a uniform nonpalindromic four-step reset,
  and actual unchanged/decreasing buffer-depth returns;
  [independent review](docs/binary-return-compatibility-review.md).
- [Terminal core centers](docs/terminal-core-centers.md): the exact
  streaming reduction, complete width-17 base/minimum-width table,
  unsuccessful mod-3 partition, new witnesses, and
  [independent review](docs/terminal-core-centers-review.md).
- [Base-4073906 shell family](docs/base4073906-shell-family.md): an
  explicit 1,583,958-digit seed and an all-parameter ordinary Lychrel proof;
  [independent review](docs/base4073906-shell-review.md).
- [Mixed carry words](docs/mixed-carry-words.md): all mixtures of two
  through seven rooted simple cycles reject at the 1,116 frozen
  prefix/suffix/parity anchors, over every integer base. Longer words
  and changed backbones remain open.
- [2-adic carry hierarchy](docs/dyadic-hierarchy.md): exact loop domains
  converge to the unique 2-adic root of `8b^2+29b+38`. Each finite
  prefix has arbitrarily large legal bases, but no fixed positive base
  supports the entire chain; [independent review](docs/dyadic-hierarchy-review.md).
- [Binary buffer returns](docs/binary-buffer-return.md): explicit local
  returns at every exterior width show that the current arbitrary-gap,
  independent-carry graph cannot become empty. They do not construct
  an actual recurrent trajectory;
  [independent review](docs/binary-buffer-return-review.md).
- [Reference proofs](docs/reference-proofs.md): all phases, reversals,
  polynomial expansions, entry paths, and non-palindrome arguments for
  binary 22 and base-four 318; sources for the other reference constructions.
- [Carry and modular analysis](docs/carry-and-modular-analysis.md): complete
  one-step palindrome criteria, the binary exception, block carry maps,
  counting consequences, and a rigorous limitation of fixed coprime moduli.
- [Exact symbolic method](docs/symbolic-method.md): the derivation from
  repeated digits and words to polynomial identities, seed-entry induction,
  and an exhaustive root-bound proof of non-palindromicity.
- [Family classification](docs/family-classification.md): exact phase
  rotations and parameter shifts, cycle-boundary handling, witnesses,
  and the distinction between seed counts and family counts.
- [Power-of-two bases](docs/power-of-two-family.md): a common construction
  and its algebraic transitions for every base `b=2^r`.
- [Binary core dynamics](docs/binary-core-dynamics.md): a finite core map,
  a sufficient infinite-step criterion, and three constructions with two
  independent parameters, including a repeated three-bit block.
- [Beyond the carry boundary](docs/nonpower-boundaries.md): exact
  overshoot words in arbitrary bases, wider-core successors, and explicit
  counterexamples to extending the original family to all even bases.
- [Direct symbolic exploration](docs/symbolic-orbits.md): searching entire
  templates, proving each edge, and handling parameter-shift recurrences.
- [Two growing runs](docs/two-front-dynamics.md): restrictions on their
  digits and an exact reversal rule for quadratic coefficient triples.
- [Coefficient-orbit certificates](docs/coefficient-orbit-method.md): exact
  reversals without fitting, common parameter bounds, and scaled closure.
- [Equal nonextreme interiors](docs/equal-interior-search.md): exact bulk
  periods and a bounded search of 159,792 one-run and two-run templates.
- [Base-26 core and outer equations](docs/base26-core-analysis.md): a
  general-base core map, an exhaustive carry-word search, and a congruence
  obstruction to this architecture in bases congruent to one modulo three.
- [Normalized shell search](docs/normalized-shell-search.md): exact core
  normalization, bounded cross-base experiments, and comparisons with
  direct symbolic certificates.
- [Fixed-carry rigidity](docs/carry-skeleton-rigidity.md): replayable linear
  certificates showing why the saved layouts and carries force their bases.
- [Variable-carry search](docs/variable-carry-search.md): Boolean carry
  constraints, an exact binary transfer, and carefully bounded exclusions.
- [Outer-shell language](docs/outer-carry-language.md): a finite automaton
  covering every word length and a complete classification in bases 2--36.
- [Outer-base arithmetic](docs/outer-base-arithmetic.md): an exact criterion
  for every base and an explicit infinite sequence of compatible shells.
- [Quotient shell family](docs/quotient-outer-family.md): shortest shells
  in bases `b_0=26, b_(j+1)=4096*b_j+14490`, but a complete symbolic
  graph proves that among all bases `b=26 mod128`, only 26 admits the
  specified four-half-step returning core, at any core width;
  [independent review](docs/quotient-outer-family-review.md).
- [Dyadic core-base sieve](docs/dyadic-core-base-sieve.md): complete
  symbolic graphs exclude nine disjoint base progressions except base
  26, retaining every finite exceptional branch by exact singleton
  evaluation. The core-base upper asymptotic density is at most 17/192;
  [independent review](docs/dyadic-core-base-sieve-review.md).
- [All-width core returns](docs/core-return-automaton.md): a necessary and
  sufficient finite automaton for the two-map core return, including its
  odd and even center conditions; [additional checks](docs/selected-outer-family-core-returns.md)
  at bases 92, 380, and 1532.
- [Base-26 core loops](docs/base26-core-loops.md): two repeatable blocks,
  mixed cores, and infinite families with independent core and shell growth.
- [Complete base-26 core language](docs/base26-complete-core-language.md):
  an exact recursive grammar, generating function, and representatives
  after removing core-step and shell-padding equivalences.
- [Core-base arithmetic](docs/core-base-arithmetic.md): universal modular
  obstructions and all-width decisions for bases 2--150.
- [Symbolic base classification](docs/parametric-core-base-classification.md):
  complete decisions through core width eleven without a base cutoff,
  and a proof that bounded core width permits only finitely many bases.
- [Symbolic carry elimination](docs/parametric-core-layers.md): complete
  all-base classification through core width fifteen, two further core
  bases, and an explicit 9008-digit ordinary Lychrel seed in base 27026;
  [independent conceptual review](docs/parametric-core-layers-review.md).
- [Quantitative core-base bounds](docs/quantitative-core-base-bounds.md):
  an explicit necessary bound of order `n*2^n` on the accepting base
  at core width n, derived from dyadic center coefficients and a norm bound,
  with an [independent proof review](docs/core-base-bound-review.md).
- [Repeated carry paths](docs/core-base-carry-pumping.md): actual-state
  loop rigidity and a quadratic invariant resolve 129 controlled attempts
  to generate infinitely many different bases.
- [Width-fifteen carry cycles](docs/width15-carry-pumping.md): exact
  all-repetition conclusions for 245,307 of 245,322 insertion templates;
  norm and conic identities reduce two remaining loops to explicit
  recurrence target equations. This historical report leaves fifteen
  templates unresolved; the complete resolution is linked below;
  [independent review](docs/width15-carry-pumping-review.md).
- [Base-27026 self-loop exclusion](docs/base27026-self-loop.md) and
  [base-51326 self-loop exclusion](docs/base51326-self-loop.md): complete
  modular periods and odd-prime matrix lifting solve both remaining
  target equations at these loops for every repetition count.
- [Remaining carry-loop equations](docs/carry-pumping-remainder.md):
  seven saved forms reduce to two conics and finite recurrence targets;
  matrix lifting resolves all twelve remaining templates.
- [Complete controlled catalogue](docs/complete-carry-pumping-catalogue.md):
  all 245,322 templates are classified at every repetition count.
  No fixed single-cycle insertion generates a different accepting base.
- [Quadratic-character obstructions](docs/outer-quadratic-obstructions.md):
  universal shell-base restrictions, prime-factor certificates, and a
  density-zero consequence for this shell architecture.
- [Families in bases 50, 98, and 146](docs/extended-base-shell-families.md):
  explicit outer words, cores, four-phase identities, and proved seeds.
- [A family in base 1286](docs/base1286-shell-family.md): a seven-digit
  core, exact four-phase proof, and a fully specified 2416-digit seed.
- [A family in base 2906](docs/base2906-smt-family.md): a variable-base
  digit-constraint discovery, a shortest width-15 returning core, and a
  fully specified 3740-digit ordinary Lychrel seed with an all-parameter
  proof; [independent review](docs/base2906-independent-review.md).
- [Base-2906 carry structure](docs/base2906-carry-structure.md): exact
  shared prefix with base 26, failed cross-splices with base 1010, and
  an all-repetition obstruction for a specified finite carry catalogue.
- [Universal core lifts](docs/universal-core-lifts.md): two block extensions
  of every returning core, arbitrary palindromic mixtures, and explicit
  base-1286 families with independent core and shell parameters.
- [Run-extended core lifts](docs/run-core-lifts.md): arbitrary internal
  zero/maximum run lengths in every accepting base, a countable alphabet
  of palindromic mixtures, and an [independent algebra review](docs/run-core-lifts-review.md).
- [Shared complete core counts](docs/shared-core-language.md): exact
  generating functions in bases 26, 1010, and 1106, complete grammars in
  five bases, and explicit counterexamples to a universal denominator.
- [Shared literal core grammar](docs/shared-core-grammar.md): one complete
  seven-junction structure in three bases, unique representatives under
  core stepping, and explicit cores missed by fixed-source run lifts.
- [Universal core insertions](docs/universal-core-insertions.md): two
  further constructions in every accepting core base, derived from the
  missing words and proved through all four intermediate phases.
- [Universal two-source wrappers](docs/universal-core-wrappers.md):
  independently chosen same-base outer and inner cores, arbitrary run
  extensions, and eight exact polynomial identities proving closure.
- [Complete composition codes](docs/shared-core-codec.md): a literal
  bijection between every four-step returning core in bases 26, 1010,
  and 1106 and finite words over two weighted symbols.
- [Base-146 constructor obstruction](docs/core-constructor-obstructions.md):
  its complete eight-junction grammar and exact counting law, plus an
  infinite unbordered family that no finite seed set with the old
  constructors can generate completely.
- [Fixed core contexts](docs/fixed-core-contexts.md): four finite checks
  certify an exterior context for every same-base inner core, with exact
  composition and a new asymmetric base-146 constructor.
- [Base-146 context shell families](docs/base146-context-shell-families.md):
  the new cores combined with a verified outer shell give explicit
  ordinary Lychrel seeds for two independent parameters, starting with
  a fully specified 180-digit base-146 seed.
- [Complete base-146 codec](docs/base146-core-codec.md): an all-width
  literal bijection with codes over `1,L,K` of weights 1,13,14, using
  two auxiliary languages; adding only the ordinary K context remains
  incomplete even with arbitrary finitely many seeds. An
  [independent review](docs/base146-core-codec-review.md) checks the
  elimination and arbitrary-phase obstruction.
- [Complete branch-state codecs](docs/branch-core-codecs.md): literal
  bijections in bases 50, 98, and 1286 using 24, 60, and 18 states,
  with a proof that unrestricted weighted free alphabets cannot suffice;
  [literal tables](docs/branch-core-literal-tables.md) and
  [independent review](docs/branch-core-codec-review.md).
- [Inverse lift and primitive cores](docs/core-lift-normal-form.md):
  lift B preserves both success and failure, has a unique primitive root,
  and composes by multiplication of odd exponents.
- [Base-1286 tail separation](docs/base1286-mixed-tail-separation.md):
  all mixed-block palindrome families have pairwise inequivalent exact
  polynomial tails, with an explicit width generating function.
- [Irreducible palindromic cores](docs/irreducible-palindromic-core-bases.md):
  forced carry swapping classifies this subclass through width 21 over
  every integer base, finding exactly bases 2, 50, and 1286.
- [Two-successor palindrome recurrence](docs/palindromic-core-recurrence.md):
  explicit inward equations leave at most two successors in every even
  base, with complete all-width decisions in 53 selected bases.
- [Inverse palindrome recurrence](docs/palindromic-core-positive-search.md):
  at most two predecessors in every base, a source-state theorem, and
  complete compatible-residue scans through base ten million.
- [Local forest constraints](docs/palindromic-forest-obstructions.md): no
  two-step mergers in even bases, a longer unreachable merger, and two
  reachable-state obstructions to proposed forest invariants.
- [Modular carry centering](docs/modular-carry-centering.md): a four-step
  base-50 obstruction modulo seven, with verified modular invariants
  on six other complete reachable graphs.
- [Four-successor unrestricted recurrence](docs/core-return-recurrence.md):
  a sharp local bound in every integer base and a complete classification
  of compatible four-step shells through base 2000, without a core-width cap.
- [Six additional shell families](docs/discovered-shell-families.md):
  full reversal expansions and proved seeds in bases 950, 1010, 1106,
  1502, 1538, and 1634; the base-1634 seed has 433 digits.
- [Longer core returns](docs/long-core-returns.md): a finite graph for any
  fixed return length, complete eight-step decisions, and a bounded
  twelve-step follow-up, with an [independent audit](docs/long-core-return-audit.md).
- [Reduced twelve-step graphs](docs/core-endpoint-graph-reduction.md):
  endpoint constraints and certified dead-end removal close the previously
  unresolved cases in bases 14, 20, 24, and 36 at every core width.
- [Core image language](docs/core-image-language.md): an exact four-state
  preimage recognizer, multiplicity formula, and complete sixteen-step
  exclusions in bases 14, 20, 24, and 36 at every core width.
- [Exact normalized core images](docs/core-exact-image-language.md):
  a 64-state subset recognizer and universal finite padding bound, yielding
  complete twenty-step exclusions in bases 14, 20, 24, and 36.
- [Repeated core images](docs/repeated-core-image-languages.md): an exact
  finite recognizer at every fixed predecessor depth, a uniform five-state
  second-image padding graph, and strict second/third-image obstructions.
- [Short absorption phases](docs/short-absorption-core-dynamics.md):
  logarithmically many seeds cover all cycles meeting a width-four
  absorption phase; a universal reset explains the base-26 cycle.
- [Last-digit-one plateaus](docs/one-digit-plateaus.md): exact compressed
  dynamics and carry forcing, with arbitrary-width counterexamples to
  deciding continuation from a fixed number of exterior digits.
- [Reachable plateau carries](docs/reachable-plateau-carries.md): an exact
  opposite-sum quotient, constant-boundary escape equations, and long
  endpoint-history counterexamples on the actual base-1634 `021` orbit.
- [Raw predecessor carry depth](docs/raw-plateau-carry-depth.md):
  one genuine predecessor still permits arbitrarily deep carries;
  six consecutive predecessors bound the stable base-1634 boundary
  decision depth by 13, independently of word length.
- [Acceptance-aware carry depth](docs/raw-plateau-acceptance.md):
  language-preserving pruning improves the base-1634 bound to 10 with
  six raw predecessors and to 8 with eleven, under the same endpoints.
- [Exact plateau completions](docs/raw-plateau-completion.md): two
  eleven-predecessor witnesses disprove a depth-two bound for that image
  class and a successor rule based only on the four outer folded pairs.
- [Plateau history and seed selection](docs/raw-plateau-history.md):
  maximal exact history plus a residue selects the seed branch in every
  even base; a twelve-predecessor counterexample and complete frontier
  audit sharpen the limits of fixed-depth history in base 1634.
- [Uniform plateau buffers](docs/uniform-plateau-buffers.md): an exact
  constant-center insertion law constructs infinitely many depth-three
  P11 counterexamples with both width-dependent seed residues;
  [independent review](docs/uniform-plateau-buffers-review.md).
- [Uniform-buffer arithmetic](docs/uniform-buffer-arithmetic.md): complete
  insertion congruences, nonunit-center character obstructions, and
  necessary return-period divisors, including 628705 for unit centers
  in base 1634; a separate 128-map finite nonseed control is retained.
- [Core-period congruences](docs/core-period-congruences.md): necessary
  conditions for every return radius and exact candidate progressions.
- [Core endpoint dynamics](docs/core-endpoint-dynamics.md): a finite set
  of permitted last digits for every indefinitely surviving normalized core.
- [Period-independent core termination](docs/normalized-core-termination.md):
  complete exclusions through initial width seven in base 14 and width six
  in bases 20, 24, and 36, allowing arbitrary periods and later widths.
- [One-run boundary dynamics](docs/one-run-boundary-dynamics.md): exact
  canonical boundaries, a base-four control, and monotonicity obstructions,
  with an [independent audit](docs/one-run-boundary-audit.md).
- [Fixed-period one-run decisions](docs/one-run-period-automaton.md): a
  carry graph covering every finite boundary width, minimum-period bounds,
  and the original period-twelve searches.
- [One-run growth obstruction](docs/one-run-reverse-automaton.md): a
  boundary-independent congruence and complete exclusion of base-six
  period twelve, including both previously unresolved patterns.
- [Endpoint growth bounds](docs/exterior-growth-bounds.md): thirty-state
  integer potentials exclude base-six one-run period sixteen, giving
  minimum period twenty; the surviving period-twenty patterns are saved.
- [Universal endpoint growth](docs/universal-exterior-growth.md): explicit
  potentials give the sharp endpoint-cycle interval in every base and
  finite-path digit-growth bounds, independently of the interior structure.
- [Maximal-growth endpoint language](docs/exterior-equality-language.md):
  an exact atom grammar for the equality case, including every remaining
  period-twenty endpoint pattern and its bulk-phase alignment.
- [Period-twenty block induction](docs/exterior-block-period-twenty.md):
  a uniform insertion theorem for arbitrarily wide exterior blocks excludes
  base-six one-run period twenty, originally giving a lower bound of 24,
  with an [independent mathematical review](docs/exterior-block-period-twenty-review.md).
- [Period-twenty-four frontier](docs/exterior-block-period-twenty-four.md):
  exactly four unit-cost endpoint edges per candidate walk, and exclusion
  when both boundaries in every phase have at most 32 digits. The later
  [two frontier calculations](docs/one-run-frontiers.md) cover all widths
  through period 44 in base six and period 42 in decimal.
- [Arbitrary-degree coefficient orbits](docs/multi-front-coefficient-orbits.md):
  exact reversal formulas for multiple growing runs, full-tail comparisons,
  and a constant-drift obstruction with an [independent review](docs/polynomial-drift-review.md).
- [Periodic-word coefficient orbits](docs/periodic-polynomial-orbits.md):
  exact base-digit reversal for arbitrary fixed repeated words, rational
  carry normalization, and a 7,804-template search with four known-tail entries.
- [Periodic interior carries](docs/periodic-bulk-dynamics.md): an all-base
  theorem forcing two-digit periodic outer interiors to become constant
  in any positive-growth return, plus a three-digit search of 9,852 templates
  and an [independent review](docs/periodic-bulk-review.md).
- [Local periodic obstructions](docs/periodic-local-obstructions.md):
  sixteen nonconstant width-three components are excluded at arbitrary
  boundary width; strict overflow alternation has finite duration in bases 3 and 4.
- [Binary minimum-growth boundaries](docs/binary-minimum-growth-boundaries.md):
  an all-width six-state induction forces constant outer interiors at
  return growth rate one half, for every proposed interior word period.
- [Fixed temporal binary boundaries](docs/binary-fixed-temporal-boundaries.md):
  complete radial carry graphs exclude period/growth pairs `(8,6)` and
  `(10,6)` at arbitrary exterior width, interior word period, and center.
- [Binary two-copy exclusions](docs/binary-two-copy-boundaries.md):
  complete temporal graphs exclude growth 12 at periods 16, 18, 20,
  and 22, with independent reconstruction of 713,124 states.
- [Binary periodic overflow](docs/binary-periodic-overflow-schedules.md):
  every eventually periodic overflow sequence of least period at most
  18 on an infinite trajectory must alternate, without fixing any
  temporal digit period or assuming the digits are periodic.
- [One extra binary overflow](docs/binary-single-extra-overflow.md):
  `11(01)^k` is impossible as an eventually repeating overflow schedule
  for every k>=0, by a fixed finite seed and an arbitrary-width inverse
  carry lemma; see the [independent review](docs/binary-single-extra-overflow-review.md).
- [Multiple extra binary overflows](docs/binary-multiple-extra-overflows.md):
  infinitely many isolated pulses require gaps tending to infinity,
  while an infinite tail of double-pulse clusters is impossible even
  with unbounded gaps; [independent review](docs/binary-multiple-overflow-review.md).
- [Alternating mixed pulse clusters](docs/binary-mixed-pulse-languages.md):
  singleton and double clusters cannot alternate forever, even with
  arbitrary positive gaps; remaining nonalternating periodic schedules
  need at least four optional overflows in a repeating pair word;
  [independent review](docs/binary-mixed-pulse-review.md).
- [Periodic boundary synthesis](docs/periodic-boundary-synthesis.md): exact
  exterior and center interfaces; bounded exterior widths exclude every
  temporal period of nonconstant three-digit bulk returns in bases 2--7.
- [Known-family mutations](docs/known-family-mutations.md): a simultaneous
  17-choice theorem and shorter certified predecessors in base 17.
- [Experiment log](docs/experiments.md): commands, bounded search results,
  negative results, and the next research questions.

## Run from the repository root

Use Python 3.10 or later. The reference library needs only the standard
library. The primary searches use [C++20, GMP and OpenMP](docs/native-search.md).
The commands below compile their native engine on demand. Add
`--bin-dir build/native` to a native subcommand to reuse the CMake
build. All seed arguments are integers written in decimal, even when
the selected base differs.

```bash
# Exact digits and carry chains.
python3 -m lychrelf trace 196 --base 10 --steps 10

# Discover an affine run family and certify every parameter.
python3 -B scripts/native_scan.py patterns 318 --base 4 --steps 120

# Search repeated words, with an exact root-bound palindrome check.
python3 -B scripts/native_scan.py block-patterns 22 --base 2 --steps 200 --max-block-width 4

# Generate a certified family in a chosen power-of-two base.
python3 -m lychrelf power-family --base 8

# Recover and certify published examples in bases 2, 4, 11, 17, and 26.
python3 -B scripts/native_scan.py examples --output build/known_examples.json

# Re-certify saved seeds and classify their eventual affine families.
python3 -m lychrelf classify results/multibase_1_1024_steps300.json \
  --output results/family_catalogue_1_1024.json

# Bounded parallel multibase search; --stop is exclusive.
python3 -B scripts/native_scan.py study --bases 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 \
  --start 1 --stop 1025 --steps 300 --pattern-steps 300 --workers 2 \
  --output build/multibase_1_1024_steps300.json

# Revisit saved unresolved seeds with the repeated-word search.
python3 -B scripts/native_scan.py followup --all-survivors \
  --output build/block_followup_all.json

# Reproducible finite checks of the independently proved carry criteria.
python3 scripts/check_carry_criteria.py

# Compare one structured template in bases 2..36 and 64,128,256.
python3 scripts/probe_template.py

# Enumerate short cores directly inside growing shells, with exact edges.
python3 scripts/explore_shells.py

# Check the binary finite-core criterion and certify every accepted family.
python3 scripts/check_binary_cores.py

# Solve necessary column equations for transferring reference families.
python3 scripts/analyze_carry_skeletons.py

# Compare compatible outer shells with exact core recurrences.
python3 scripts/search_shell_core_map.py

# Classify the outer equations at every word length, for bases 2..36.
python3 scripts/outer_carry_automaton.py

# Use the all-base arithmetic criterion and check an infinite shell family.
python3 scripts/probe_outer_bases.py --max-base 20000 \
  --output results/outer_base_arithmetic_bases2_20000.json

# Decide the specified four-step core return without a width cutoff.
python3 scripts/core_return_automaton.py
python3 scripts/base26_core_loops.py
python3 scripts/base26_complete_core_language.py
python3 scripts/probe_core_base_arithmetic.py
python3 scripts/certify_extended_base_shells.py
python3 scripts/parametric_core_bases.py --max-width 11
python3 scripts/certify_base1286_shell.py
python3 scripts/certify_universal_core_lifts.py
python3 scripts/certify_run_core_lifts.py
python3 scripts/validate_run_core_lifts.py
python3 scripts/classify_shared_core_languages.py
python3 scripts/validate_shared_core_languages.py
python3 scripts/certify_shared_core_grammar.py
python3 scripts/validate_shared_core_grammar.py
python3 scripts/certify_universal_core_insertions.py
python3 scripts/validate_universal_core_insertions.py
python3 scripts/certify_core_wrappers.py
python3 scripts/validate_core_wrappers.py
python3 scripts/certify_shared_core_codec.py
python3 scripts/validate_shared_core_codec.py
python3 scripts/audit_unary_core_closure.py
python3 scripts/certify_core_constructor_obstructions.py
python3 scripts/validate_core_constructor_obstructions.py
python3 scripts/certify_core_contexts.py
python3 scripts/validate_core_contexts.py
python3 scripts/certify_base146_context_shells.py
python3 scripts/validate_base146_context_shells.py
python3 scripts/certify_base146_core_codec.py
python3 scripts/validate_base146_core_codec.py
python3 scripts/certify_core_base_bounds.py
python3 scripts/validate_core_base_bounds.py
python3 scripts/certify_binary_single_extra_overflow.py
python3 scripts/review_binary_single_extra_overflow.py
python3 scripts/core_lift_normal_form.py
python3 scripts/classify_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_bases.py
python3 scripts/check_base1286_tail_separation.py
python3 scripts/probe_core_carry_pumping.py
python3 scripts/validate_core_carry_pumping.py
python3 scripts/check_outer_quadratic_obstructions.py
python3 scripts/search_core_return_bases.py --min-base 2 --max-base 2000 --state-cap 100000
python3 scripts/validate_extended_core_search.py
python3 scripts/certify_discovered_shell_families.py
python3 scripts/scan_palindromic_core_bases.py
python3 scripts/validate_palindromic_core_positive_search.py
python3 scripts/probe_palindromic_forest_invariants.py
python3 scripts/probe_modular_carry_centering.py
python3 scripts/probe_short_absorption_cores.py
python3 scripts/validate_short_absorption_cores.py
python3 scripts/probe_one_digit_plateaus.py
python3 scripts/validate_one_digit_plateaus.py
python3 scripts/probe_reachable_plateau_carries.py
python3 scripts/validate_reachable_plateau_carries.py
python3 scripts/probe_raw_plateau_carry_depth.py
python3 scripts/validate_raw_plateau_carry_depth.py
python3 scripts/review_raw_plateau_images.py
python3 scripts/probe_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_acceptance.py
python3 scripts/validate_raw_plateau_completion.py
python3 scripts/review_raw_plateau_completions.py
python3 scripts/certify_periodic_local_obstructions.py
python3 scripts/validate_periodic_local_obstructions.py
python3 scripts/certify_binary_minimum_growth.py
python3 scripts/validate_binary_minimum_growth.py
python3 scripts/certify_binary_temporal_boundaries.py
python3 scripts/validate_binary_temporal_boundaries.py
python3 scripts/certify_binary_overflow_schedules.py
python3 scripts/validate_binary_overflow_schedules.py
python3 scripts/certify_binary_two_copy_boundaries.py
python3 scripts/validate_binary_two_copy_boundaries.py

# Exhaust the eight-step return graphs and compare their full languages.
python3 scripts/long_core_return_automaton.py --radius 2 --max-seconds 180 \
  --max-states 200000 --output results/long_core_return_automata_radius2.json
python3 scripts/validate_long_core_returns.py
python3 scripts/probe_core_period_congruences.py
python3 scripts/validate_core_endpoint_dynamics.py
python3 scripts/search_normalized_core_termination.py
python3 scripts/validate_normalized_core_termination.py
python3 scripts/endpoint_pruned_core_returns.py --radius 3 \
  --output results/endpoint_pruned_radius3_reduced_graphs.json.gz
python3 scripts/validate_endpoint_pruned_graphs.py
python3 scripts/image_filtered_core_returns.py --bases 14 20 24 36 \
  --radius 4 --max-states 10000 --max-seconds 10 \
  --output results/image_filtered_radius4_graphs.json.gz
python3 scripts/validate_core_image_language.py
python3 scripts/validate_core_exact_image.py
python3 scripts/exact_image_filtered_core_returns.py --bases 14 20 24 36 \
  --radius 5 --max-states 10000 --max-seconds 10 \
  --max-short-candidates 1000000 --max-short-seconds 10 \
  --output results/exact_image_filtered_radius5_graphs.json.gz
python3 scripts/validate_exact_image_core_graphs.py

# Derive one-run boundaries and arbitrary-degree polynomial reversals.
python3 scripts/analyze_one_run_boundaries.py
python3 scripts/probe_one_run_periods.py
python3 scripts/validate_one_run_periods.py
python3 scripts/close_one_run_period_twelve.py
python3 scripts/validate_one_run_period_twelve.py
python3 scripts/certify_exterior_growth_bounds.py
python3 scripts/validate_exterior_growth_bounds.py
python3 scripts/classify_exterior_equality.py
python3 scripts/validate_exterior_equality.py
python3 scripts/certify_exterior_block_twenty.py
python3 scripts/validate_exterior_block_twenty.py
python3 scripts/review_exterior_block_twenty.py
python3 scripts/certify_exterior_block_twenty_four.py
python3 scripts/validate_exterior_block_twenty_four.py
python3 scripts/probe_multifront_polynomials.py
python3 scripts/classify_polynomial_results.py
python3 scripts/followup_multifront_polynomials.py
python3 scripts/probe_periodic_polynomials.py
python3 scripts/validate_periodic_polynomials.py
python3 scripts/review_periodic_supported_denominators.py
python3 scripts/analyze_periodic_bulk.py
python3 scripts/probe_three_digit_interiors.py
python3 scripts/validate_periodic_bulk.py
python3 scripts/review_periodic_bulk.py

# Vary all internal carries while retaining the base-26 phase layout.
python3 scripts/search_layout_carries.py
python3 scripts/classify_carry_results.py

# Recover known cycles directly from their initial quadratic polynomials.
python3 scripts/recover_coefficient_controls.py

python3 -m unittest discover -s tests -v
```

Commands emit JSON. `--output` writes it to a file. The exact arithmetic
core stores digits least significant first; displayed numerals, repeated
words, and template signatures are most significant first.

The affine detector uses three fitting cycles and at least three additional
validation cycles by default. Its default bounds are period 12 and entry
step 64. These bounds limit discovery, not the scope of a successful
symbolic certificate. The repeated-word detector uses aligned chunks with
fixed boundary words; it is not a complete parser for every possible block
decomposition. Its limitations are recorded in the experiment log.

## Evidence levels

| Status | Meaning |
| --- | --- |
| `palindrome_found` | Exact calculation reached a palindrome. |
| `unresolved_within_limit` | No palindrome within the finite limit; no proof follows. |
| `empirical_pattern` / `empirical_block_pattern` | Finite samples fit a proposed family. |
| `verified_symbolic_family` / `verified_symbolic_block_family` | Exact identities and non-palindromicity hold for every nonnegative parameter; a seed entry is still required. |
| `verified_symbolic_orbit` | Universal edges and a positive parameter-shift recurrence prove every member of the starting template, including its symbolic preperiod. |
| `verified_binary_core` | A finite core satisfies the documented theorem, proving its four-phase shell family for every k >= 2. |
| `verified_coefficient_family` | Exact quadratic reversals, positive scaled closure, and nonpalindrome bounds prove the family on one explicit common parameter domain. |
| `verified_polynomial_family` | The same obligations hold for every coefficient of an arbitrary supported polynomial degree, including any symbolic prefix. |
| `verified_one_run_boundary_family` | Exact canonical boundary recurrence with positive growth and nonpalindromicity proves a one-run family on one common domain. |
| `verified_constant_drift_obstruction` | An invariant sign region forbids any future finite scaled polynomial return; it does not decide a seed's Lychrel status. |
| `finite_columns_feasible` | A carry assignment solves the sampled layout; the separate all-parameter certificate must be checked. |
| `no_assignment_for_sampled_layout` | An exact complete search excludes the specified finite column system, hence that all-parameter layout. |
| `node_limit_reached` | Carry feasibility remains unresolved within the computational budget. |
| `proved_by_symbolic_family` / `proved_by_symbolic_block_family` | The infinite family and the specific seed's complete entry path are verified. |
| `finite_checks_passed` | Regression checks passed; this status alone is not an infinite proof. |
| `not_verified` / `rejected_seed_prefix` | An obligation failed; eventual palindrome formation is not implied. |

The proofs use explicit algebra and exact integer/rational arithmetic.
The implementation is not a formally verified theorem-prover kernel.
Rediscovered published constructions are not claimed as new results.

## Current findings

The initial scan of seeds 1 through 1024 in bases 2 through 16 certified
339 binary seeds and 36 base-four seeds. Exact grouping reduces those
375 seeds to five binary template classes and one base-four class under
the documented rotation-and-shift relation. Separate groups are not, by
themselves, a proof of disjoint orbits or a complete classification.

Five reference examples in bases 2, 4, 11, 17, and 26 have complete
certificates. The base-four seed `318 = 10332_4` enters a six-phase family;
its complete derivation is in the reference notes. The power-of-two note
explains the shared construction behind periods `2r+2` in bases `2^r`.
No decimal Lychrel proof is claimed.

The binary core map now proves three constructions with a second independent
parameter. For `A_k(W) = 10 1^k W 0^(k+1)`, the cores are
`W=(001)^m0001` for `m>=0`, and `W=01 0^s 10 1^t 01` for `s>=2`
with `t=s` or `t=s-1`. In each case, four steps take `A_k(W)` to
`A_(k+1)(W)`, with no intervening palindrome. Together with core `01`,
these constructions explain the five stored binary representatives.
The complete proofs include the central words, their fixed-width reversals,
and all parameter bounds. No claim of novelty is made.

Exhaustive enumeration of 131,071 cores of widths 2 through 18 finds 55
satisfying this sufficient criterion; every hit also passes the existing
polynomial verifier. This does not classify every four-phase family.
The separate direct symbolic search covers 23,132 shell templates and
certifies 29, all aligned with previously recorded families. Its failures
and restricted alphabets are documented rather than treated as
nonexistence results.

For the generalized shell `U (b-1)^k W 0^k V`, with `|U|=|V|+1`,
the documented two-step outer equations require `3*value(U) = 1 mod (b-1)`.
Thus this precise architecture is impossible when `b = 1 mod 3`, including
base ten. A finite automaton now classifies the outer equations at every
word length in bases 2--36: exactly bases 2, 14, 20, 24, 26, and 36 work.
An accepting-state predecessor argument excludes every odd base at every
width; together with the congruence, this requires `b = 0 or 2 mod 6`.
An exact multiplicative-group criterion now decides shell existence for
every base, and every successful base has just one shortest prefix followed
by maximum-digit padding. The explicit infinite sequence
`b_m = 3*2^(2m-1)-4`, starting `2,20,92,380,1532,...`, has minimum prefix
width `2m`. A survey through base 20,000 finds 1,846 compatible bases;
the theorem, rather than the survey, supplies the all-base conclusion.
The subsequent core-base theorem shows that every nonbinary member of
this particular infinite shell sequence fails the four-step core return:
these bases are divisible by four, which has a universal obstruction.

A second finite automaton decides the four-step core-return equation at
every core width. Among bases 2--36, only 2, 18, and 26 admit such a core.
Intersecting with the outer shells leaves **only 2 and 26 for this precise
four-step architecture**. This upgrades the earlier bounded negatives in
14, 20, 24, and 36 to all-width exclusions. Longer core cycles and other
architectures remain open.

An unrestricted core-base survey through 150 finds four-step cores only
in 2, 18, 26, 50, 98, and 146 within that range. Compatible outer shells
and explicit nonpalindrome witnesses give complete infinite families in
**50, 98, and 146**, with proved starting words of 80, 89, and 166 digits
at shell parameter k=1. The saved artifacts specify their integer values
and every digit. A universal necessary condition for this core return is
`b=2 or 6 (mod 12)`; it is not sufficient.

Leaving the base variable gives a different complete result: the bases
admitting a four-step core of width at most eleven are exactly
`2,26,50,146,482,1286,34706`, without a base cutoff. Every fixed
nonpadding carry path pins at most one base, so any infinite set of
accepting bases must have unbounded minimum core width. Base 1286 also
has a compatible outer prefix of width 1204; its seven-digit core gives
a proved 2416-digit seed and an infinite family for every shell k>=1.
It is congruent to six modulo eight, disproving the stronger residue
pattern suggested by the earlier finite base survey. Bases 482 and 34706
fail the separate outer condition and supply core returns only.

There is now a quantitative restriction for every core width n:
`b < (13n+3)*2^n` for odd n and `b < 13n*2^n` for even n.
The proof combines a linear intercept-norm bound with the exact dyadic
denominator of the nonzero center coefficient. At width at most 12,
size and the necessary residue `b=2 (mod 4)` exclude every base above
638974. These bounds are conservative necessary conditions, not
existence tests or bounds on arbitrary Lychrel integers. For example,
base `2^256+2`, if accepting, requires core width at least 245.

An exact variable-base digit model now finds a core in base 2906,
outside the earlier complete survey through 2000. The search uses the
analytic width bound, Boolean carries, and linear integer constraints;
its positive solution is checked independently without a solver. Seven
other bounded queries return `unknown` and imply no exclusions. A
separate breadth-first reconstruction proves minimum core width 15
within this architecture, checking 232 states and 306 edges. The outer
prefix has width 1862, with modulus 5819, order of -2 equal to 2530,
and discrete logarithm of 3 equal to 668. Exact word identities give
`T_2906^4(A_k)=A_(k+1)` for every k>=1. All four phases have unequal
endpoints. The first seed has 3740 base-2906 digits; its full digits and
decimal encoding are saved. This is an additional proved base in the
repository, with no literature novelty or global seed-minimality claim.

Layerwise symbolic carry elimination now completes every core width
through fifteen over all integer bases, using exact interval/progression
domains and no SMT solver or numerical base cutoff. The complete base
set is `2,26,50,98,146,482,1010,1106,1286,2906,27026,34706,51326`.
The search processes 351,821 symbolic states and 351,817 edges, retaining
180 accepting paths; every complete frontier is independently rebuilt
with the original 256-carry symbolic equations. The two newly recorded
cores have minimum widths 13 and 15 in bases 27026 and 51326. Base
51326 fails the outer-shell criterion. Base 27026 has a 4497-digit
outer prefix, and exact word identities give `T^4(A_k)=A_(k+1)` for
every k>=1 with unequal endpoints in every phase. Its first seed has
9008 base digits. This is an all-base bounded-width classification;
omitted bases may still have wider cores.

The base-2906 path has an exact early accepting prefix in base 26.
Equal width with the base-1010 core does not allow direct recombination:
both cross-splices fail digit inequalities over every base. In the
specified 57-vertex carry catalogue, every closed excursion insertable
in the 2906 path is a power of one of two cycles, and both fail on
their first traversal. Thus arbitrary repetition within this catalogue
cannot yield another accepting base. A fixed-width carry-edit probe
instead reaches a known base-26 run construction at distance five.

The unrestricted inward recurrence has now been reduced to at most four
successors per state, sharply in every integer base. It completes the
specified outer-shell/four-step-core classification through base 2000:
exactly `2,26,50,98,146,950,1010,1106,1286,1502,1538,1634` qualify.
All 103 rejecting outer-compatible graphs close without a width cutoff;
no state cap is reached. Independent 256-carry enumeration reconstructs
all 132335 processed states and 135345 edges across the 115 selected
bases, including the positive search prefixes. The six newly recorded
bases have minimum core widths 150,15,12,95,30,186, respectively, and
full proved seeds of 1265,1478,1095,1852,2039,433 digits. Exact word
identities prove every shell parameter k>=1, with unequal endpoints
throughout; independent polynomial certificates confirm closure. These
are additions to this repository, without a literature novelty claim.

In base 26, let block `A=6E70C9ACP` and block `B=6E700JBIPP`, with digit
`P=25`. Expand any palindrome over the block symbols A and B, then append
`6E7` to obtain a core W. For every such core and every k>=1,

```text
N_k(W) = 1N5ELA6C P^k W 0^k D59ME5N
T_26^4(N_k(W)) = N_(k+1)(W).
```

All four phases have unequal endpoint digits. In particular, W=`A^n 6E7`
or `B^n 6E7` works for every n>=0 independently of k. The folded carry
loops prove the mixed-block statement; geometric-sum identities also
prove the two uniform families directly. Nonempty block cores do not
equal parameter-rescaled rotations of the reference `6E7` polynomial
tail. This restricted distinction is not a novelty or numerical-orbit
disjointness claim.

Both block formulas now hold for **every exact returning core**, uniformly
in its base and width. If its four intermediate words are `W,Z,F,Y`, of
widths `ell,ell+1,ell+1,ell+2`, its core blocks are
`W 0 complement(F) (b-1)` and `W 00 complement(W) (b-1)(b-1)`.
Either block can be repeated arbitrarily; any palindrome over the two
block symbols also works. Eight universal coefficient identities prove
closure, with no numerical extrapolation. Applied to the base-1286 core,
these give core widths `17n+7` and `18n+7` and exact families
`T_1286^4(A_(k,n)) = A_(k+1,n)` for independent `n>=0,k>=1`.
All phases have unequal endpoint digits. This enlarges the proved core
language within existing bases; it does not add a new accepting base.
For lift B, the converse also holds, including every intermediate domain:
an unsuccessful source cannot become successful by lifting. Appending
two zeros expresses the construction as an odd alternating word power.
Every word has a unique primitive source under this operation, computable
in linear time. Repeated applications multiply their odd exponents, so
this normal form removes a provable redundancy in future core searches.

The two lifts now allow arbitrary internal runs. For every m>=0,
their blocks have widths `2ell+3+2m` and `2ell+4+2m`. Repetition n>=0
and shell growth k>=1 remain independently selectable. Any finite
palindrome of complete `(kind,m)` symbols also returns, even with
different block widths. Exact symbolic concatenation verifies 24 free
polynomial coefficients; an independent explicit-table proof verifies
the same eight equations. Audits cover 71 source chains in 13 bases,
1704 repeated cores, 213 mixed cores, and 576 full-shell transitions.
This extends constructive freedom within known bases; tuple injectivity
and disjoint ordinary trajectories are not asserted.

For base 1286 the constructed mixed families are now pairwise distinct
even under exact polynomial parameter rescaling and phase rotation.
Equality of the even-phase invariant forces literal shell padding in
this nonsquare base, which the constructed cores cannot have. Their
core-width generating function is
`x^7*(1+x^17+x^18)/(1-x^34-x^36)`. This counts the constructed subset
of inequivalent tails; disjoint numerical orbits are not asserted.
Every nontrivial universal lift is nonpalindromic. Restricting to
palindromic cores therefore targets an irreducible subclass. Its exact
all-base classification through width 21 still gives only 2, 50, and
1286; no new accepting base is found.
An explicit local recurrence now reduces each palindromic folded state
to at most two successors, in every even base and at arbitrary width.
Ordinary and extremal branching cannot occur together. Complete graphs
in 53 selected bases are acyclic and contain only the known palindromic
cores in bases 2, 50, and 1286, each unique within its base. This is an
all-width result for those selected bases, separate from the earlier
all-base result with width bounded by 21. Universal acyclicity is open.

The inverse palindromic relation also has at most two predecessors,
now proved in every integer base. In bases congruent to two modulo four,
the three nonzero boundary states have no predecessor. Complete scans
of all 833334 bases congruent to two modulo twelve through ten million
still find only 2,50,1286 as palindromic-core positives. All searched
reachable graphs are three disjoint rooted trees; a base-six cycle
outside boundary reachability disproves the stronger all-state
acyclicity hypothesis. The observed forest property is not yet proved
for every base.

A new local theorem rules out two-step mergers of palindromic states
in every even base: immediate forks have different `(c_L,d_R)` signatures,
but predecessors of a fixed state share that signature. A base-six
five-step merger outside boundary reachability shows why this is not a
forest proof. Two base-50 reachable-state counterexamples also rule out
dropping both d carries and centering the fixed quadratic rotation by
a function of the eight carry bits alone. The global forest question
still requires a stronger invariant.

The modular version has a separate obstruction: a reachable four-step
base-50 path returns to the same carries with digit displacement `(0,13)`.
The fixed rotation has fourth power equal to the identity modulo seven,
so no carry-only translation conjugates this graph to that rotation
modulo seven or 49. By contrast, exact modular centerings are verified
on the complete reachable graphs in bases 14,26,98,146,326,1634. Rational
solutions are reduced only when their denominators are invertible.

The complete base-26 core language is now described by an unambiguous
18-state grammar. Its count by fixed width is exactly `x^3/(1-x-x^9)`.
The grammar includes internal growing runs beyond the two-block subset.
After quotienting by core steps and shell padding, the cores ending in
digit 7 give unique representatives. Distinct such representatives have
inequivalent exact polynomial tails under parameter scaling and phase
rotation; numerical orbit disjointness remains a separate question.

Complete graphs in bases 1010 and 1106 now give the analogous exact
core counts `x^15/(1-x-x^33)` and `x^12/(1-x-x^27)`. All three formulas
follow from exact polynomial balances at every useful state, giving
counts at every width and a complete actual-digit grammar. The proposed
common denominator is not universal: base 50 first disagrees at width
17 (two cores versus one), and base 1286 at width 33 (twelve versus
eleven). Independent reconstruction checks 16078 states and 16404 edges
across all five complete graphs, plus 138 polynomial identities.
Exploratory full graphs in bases 950, 1502, 1538, and 1634 remain
incomplete at the nominal 500000-state cap; no complete counting claim
is made for those bases.

The three shared-count bases also have the same complete labeled
seven-junction graph. Four deterministic paths, specified by the shortest
core W and its image F, give one grammar constructing every accepted
word in all three bases. Each word has a unique core-step representation
`Phi^j(V)` with V in the primitive grammar branch. The fixed-source
palindromic mixtures of run-extended lift blocks form a strict subset:
at widths 22,82,67 respectively they produce one primitive core while
the full grammar produces three. Two uniform missing-word formulas and
1,785 literal word/normal-form checks are recorded.

Both missing-word formulas extend to universal insertion operations.
For every valid source chain in every base, either operation produces
a valid chain with core width `5ell+7`. Eight free-polynomial identities
express the new four-phase defects as linear combinations of the source
defects; explicit digit words prove all intermediate width conditions.
Either operation can be applied again, with
`4ell_n+7=5^n*(4ell+7)`. This expands the constructive language in
existing accepting bases. It does not establish distinctness of arbitrary
operation histories or an infinite set of accepting bases.

The stronger two-source wrappers allow independent outer and inner
chains of widths ell and m in the same base. Their core widths are
`4ell+m+6+2r` and `4ell+m+7+2r` for every r>=0. Eight unrestricted
polynomial identities express all output defects in terms of the two
sources' defects; the literal words establish every intermediate domain.
The independent audit checks 8,154 chains from all 1,359 saved ordered
same-base source pairs. The older insertions are exact specializations.

For bases 26, 1010, and 1106, these wrappers with the shortest source,
the run-lift leaves, and core stepping generate the complete language.
Every core has a unique finite code over `1,L`, of respective weights
1 and `2ell+3`. Its width is ell plus the code weight. Leading `1`
symbols encode core stepping; pairs of `L` symbols delimit an inner
core in one of the two wrappers. This is a literal bijection, not only
an equality of generating functions. Independent graph enumeration
checks all 4,605 words through widths 40,86,71, together with numerical
phase checks. This classification concerns the specified four-step
core return; an ordinary Lychrel family also needs a compatible shell.
The older unary insertions and all palindromic run lifts remain
incomplete even under repeated application and arbitrary source phases:
in base 26 they first miss two primitive cores at width 23, with codes
`L11L` and `LL11`. An exact bounded closure through width 40 produces
88 of the full language's 531 primitive cores.

Base 146 has a different complete grammar: eight junctions and eighteen
literal paths cover all 48 useful states and 58 useful edges. Exact
per-state polynomial identities prove its generating function
`x^5/(1-x-x^13-x^14)`. An extra branch gives a context `K(C)=L145C0R`
that preserves every returning core. The family
`L145^(r+1)W0^(r+1)R`, of widths `19+2r`, is primitive and unbordered
for every r>=0. Every nontrivial old run lift or two-source wrapper
instead has a proper outer-core border after primitive normalization.
Thus no finite seed set with those constructors generates the entire
base-146 language, even with arbitrary source phases and padding.

The complete base-146 language now has a reversible three-symbol codec:
every returning core corresponds to exactly one finite word over
`1,L,K`, with width `5 + #1 + 13*#L + 14*#K`. Eliminating the complete
carry grammar gives two auxiliary languages E and R. In the main
language, 1 applies the core map and K applies the fixed context;
auxiliary K rules perform two different literal insertions. These
auxiliary rules are essential. The old constructors plus ordinary K
first miss code `LK` at width 32 (34 words instead of 35), and an
infinite single-border family proves that no finite seed set repairs
that smaller system. Independent graph enumeration verifies 7,308 main
and 11,228 auxiliary words through width 50, with 29,280 integer
half-step checks. The all-width result follows from grammar elimination
and unique inverse parsing.

The complete languages in bases 50, 98, and 1286 also have constructive
literal codecs, now with 24, 60, and 18 recursive states. Contracting
deterministic carry paths while retaining every intermediate center
gives a unique parse at every width. Independent reconstruction covers
29,078 original reachable states and all 1,282 useful edges. The
finite literal audit checks all 6,798 cores through width 60 and 90
longer codes. These languages cannot have a width-preserving bijection
with unrestricted words over any positive weighted alphabet and one
minimum seed: the normalized counting series has a reciprocal with a
positive coefficient at excess widths 11, 23, and 27 respectively.
The resulting state restrictions are mathematically necessary for
this class of encoding, rather than an unfinished free-alphabet search.

A separate arithmetic theorem certifies fixed contexts through four
transitions on their exterior words. It checks integrality, digit ranges,
and final closure without any inner-width bound. Certified contexts
compose by `L_new=L M L_inner`, `R_new=R_inner 0 R`, where M=b-1.
Padding is one such context, and increases width by two. The theorem
independently proves the new base-146 branch and subsumes wrapper I.
Wrapper II can fail the fixed-boundary criterion while remaining valid
under its earlier theorem; that failed generalization is documented.
Independent column arithmetic checks 377 certificates, 7,203 applications,
and 35 compositions, covering 28,952 transitions.

Combining the new base-146 cores with the previously verified 80-digit
outer prefix gives ordinary seeds `A(r,k)` for every r>=0 and k>=1.
They satisfy `T_146^4(A(r,k))=A(r,k+1)` and have width
`178+2r+2k`. Every phase has unequal first and last digits, proving
palindrome avoidance for all time. The first seed has 180 base-146
digits; its complete digit array and decimal encoding are saved.
These are proved constructions in an already accepting base. No
distinct numerical-tail or decimal-Lychrel claim is made.

Padding commutes with the partial core map, including validity of its
domain. Consequently every normalized return takes an even number of
core steps. Complete eight-reverse-add-step graphs exclude returns in
bases 14, 20, 24, and 36 at every width. Language comparison proves that
the eight-step cores in bases 2 and 26 are exactly their four-step cores,
so this extension produces no new least period. The original limited
twelve-step graphs are preserved as intermediate evidence. Endpoint
constraints and certified dead-end removal subsequently close all four
cases at every width. A deterministic four-state recognizer for images
`z+reverse_width(z)+1` now supplies a stronger necessary condition and an
exact preimage-count formula. Its complete radius-four graphs exclude
sixteen-step returns as well. A further exact recognizer retains both
additions and permits at most 64 subset states. Output padding saturates
after three pairs in even bases and one in odd bases, so arbitrary
predecessor width becomes a finite existence check. The word `001101`
shows this language is strictly smaller than the earlier H-image language.
Complete radius-five graphs, including all short-width gaps, now exclude
twenty-step returns too. The next possible ordinary period is at least
twenty-four within this shell-core architecture.

The exact image construction also iterates: every fixed predecessor
depth has a finite folded recognizer. Every cycle member must pass all
these necessary conditions. In every even base at least four, the second
image's padding graph has five states and eight edges; three padding
pairs suffice. A width-two first-image word with digits `(d-1,d)` passes
the second image exactly when `d` is not divisible by four. The fixed
word `1321` belongs to the first image in every even base at least four;
it passes the endpoint and `b+1` checksum tests but always fails the
second image. Complete third-image graphs in bases 14, 20, 24, and 36
further reject `01`, which
passes the second image. There is no uniform bound over all depths or
proved stabilization. Known recurrent controls remain accepted.

For any return radius r, the necessary checksums are
`((16^r-1)/3)*(3w-1)=0 (mod b-1)` and `w=(-1)^ell (mod b+1)`.
Their exact candidate progression now filters direct short-core checks.
An independent endpoint theorem says every normalized surviving image
has last digit d in `ceil(b/2), ceil(ceil(b/2)/2), ..., 1`, and first
digit d or d-1. Between padding removals, d follows `d'=2d-e` with
a carry bit e; padding can occur only at d=ceil(b/2). These restrictions
hold at arbitrary periods but do not yet classify all longer cycles.
In even bases, the endpoint/checksum conditions reduce any cycle
containing a four-digit padding-absorption phase to one of only
O(log b) three-digit seeds. A universal identity at b=4d-2 resets
Q_b(d) to Q_b(7) after two maps, explaining the special base-26 cycle.
The complete reduced-seed lists in 223 outer-compatible bases through
2000 yield 138 exclusions of such short-absorption cycles, two known
positive controls, and 83 explicitly unresolved bases after targeted
follow-ups. The base-1634 seed `021` remains unresolved at 8190 maps;
its long finite prefix does not establish infinite survival.

Last-digit-one cores have an exact compressed dynamics in every base
b>=3. Writing W=bV+1 and H=V+R_m(V)+1, continuation means H<b^m
and gives the successor H+R_m(H) retained at width m+1. An exact
carry-polynomial correction explains why the short binomial prefix
stops being valid. In bases 14 and 1634, finite closed carry paths
prove that no fixed exterior-digit window decides continuation
throughout the complete second-image language, even with width known.
This is not a reachability claim for Q021. In the saved base-1634
prefix every continuation test is decided by the outermost compressed
pair, and arithmetic carries already appear at output step six.

The compressed width and opposite-position digit sums now form an exact
quotient: they determine the entire next word while using approximately
half as many stored coordinates. Reachable previous-output words also
obey a near-mirror relation that gives an exact escape law from the
frequent boundary pair `(b-4,1)`. It still depends on deeper carries.
In the actual base-1634 prefix, two states have identical 2358-pair
endpoint histories and different successors; adding width modulo 16
still leaves a 2343-state history collision. These are finite predictor
lower bounds. The original 8190-map cap and terminal word are unchanged.

Consecutive raw plateau predecessors now supply a stronger constraint.
For every even base b>=6, an explicit family with one genuine predecessor
and compressed endpoints `(b-4,1)` has entering-carry decision depth
`2k+1` for arbitrary k, with either carry bit. Thus one-image membership
does not explain the shallow decisions observed in the saved orbit.
At base 1634, six consecutive raw predecessors instead give a complete
72-state, 70-edge acyclic critical-prefix graph. Its longest path has
12 edges, bounding the first noncritical inner sum by depth 13 when
one exists; a short all-critical interior gives carry zero. This applies
to stable-boundary phases of `021` after five maps, conditional on
continued last-digit-one evolution. It does not give a closed finite
update system or prove an infinite plateau. The trajectory cap is unchanged.

Acceptance-aware pruning now removes some impossible completions while
preserving the entire raw image language. With six raw predecessors,
the base-1634 graph becomes 52 states and 50 edges, improving the depth
bound from 13 to 10. With eleven predecessors, 42 states and 40 edges
give a depth bound of 8. Both require compressed endpoints `(1630,1)`;
an all-critical interior has carry zero and compressed width at most
22 or 18 respectively. Every saved stable input meets both predecessor
requirements. The observed depth-two behavior and a closed update rule
for a finite radial window remain unproved. The independent validator
checks all 238 states and 232 edges across three graphs, plus 38,772
scalar membership comparisons. No orbit maps were added.

Exact constrained completion now shows that eleven predecessors and
stable endpoints cannot by themselves imply the observed depth two.
Two certified width-19 words have first noncritical depth three and
identical first four folded digit pairs, but opposite carry drives.
Their next compressed low digits are 1630 and 1629; both next leading
digits are one. Thus that four-pair descriptor cannot determine the
successor boundary, and the stable-endpoint image subclass is not
forward invariant. All 22 predecessor maps and both successors pass
independent integer and digit-column checks. These witnesses need not
lie on the `021` orbit. Its depth-two behavior remains a seed-specific
question; the best established uniform image-class bound lies between
three and eight. Rediscovery uses system libz3 through ctypes, while
the saved positive certificates can be validated without an SMT solver.

Maximal history supplies an exact seed selector in every even base
b>=4. At width n>=3, at most b/2 words have n-2 consecutive raw
predecessors, and each comes from a unique width-two ancestor `1+b*d`.
The compressed recurrence modulo b-1 is
`V_k = 4^k*d + 2*(4^k-1)/3`; since 4 is invertible, this residue
identifies d. Selecting d=0 is exactly the continuing `021` branch
inside that maximal-history class. This needs history growing with
width, so it does not yield a finite-state continuation proof.
The old witnesses have the wrong seed residues, but a new width-20
word with twelve predecessors still has decision depth three and drive
one. Fixed history alone therefore still fails. Complete enumeration
at the six deepest eleven-predecessor frontier states proves that
drive-one depth is at most seven; depth eight, if attainable, requires
drive zero and width at least 22. The general bound remains eight.
The original `021` trajectory cap remains 8190 maps.

The proposed repair using fixed history plus the seed residue now also
has a constructive obstruction. In every even base, a symmetric uniform
center loses at most three protected digits per raw map, while its bulk
digit evolves by multiplication by four modulo b-1. An explicit eleven-map
base-1634 chain therefore admits arbitrary center inflation. Solving
385 exact congruences selects insertion lengths `1574+628705j`, giving
widths `1629+628705j`, j>=0. Every word has stable endpoints, decisive
depth three, and both width-dependent `021` residues modulo 1633 and
1635. The first member differs from the saved seed state at that width.
These are fixed-history counterexamples, not seed trajectories or
Lychrel constructions. Maximal history remains essential to the exact
ancestor selector.

Separately, complete normalized-core orbits exclude every cycle touching
width at most seven in base 14 or at most six in bases 20, 24, and 36,
without limiting the period or later core widths. The audit replays
10,091,609 digit-map steps and 91,164,552 checksum values.

Across variable bases, all 129 controlled carry-pumping templates fail
to produce infinitely many bases; the remaining repeated-edge cases
are settled by a quadratic invariant. Quadratic-character obstructions
give the stronger outer-shell requirement `b=0,2,8 (mod 12)` and hence
`b=2 (mod 12)` for a compatible four-step family. The outer-compatible
bases have natural density zero, using the explicitly stated divergence
of reciprocal primes in a reduced residue class. These restrictions
apply to this architecture rather than to Lychrel numbers in general.

In base 17, seventeen independent `0/G` digit choices give `2^17` infinite
predecessor templates that coalesce with the published family in two steps.
Two other certified predecessors have 76 digits. These enlarge a known
orbit's basin; they do not supply a new recurrent mechanism or a minimality
claim. Fixed-layout carry equations also prove that the five reference
families cannot be transferred to other bases while preserving those exact
layouts and carries, even when every fixed digit position may change.

Allowing all 94 internal carries of the base-26 layout to vary recovers its
original family and a binary transfer that exactly matches the known binary
tail. Complete Boolean search excludes this same layout in base three;
eight other tested bases remain unresolved at 20,000 nodes each. A separate
coefficient explorer recovers all published controls and power-of-two
families from exact reversal formulas, keeping a single valid parameter
domain throughout the proof. The equal-interior search certifies no new
cycle among its 159,792 short templates; it leaves 64,531 unclosed after
24 exact edges, so it does not establish a general obstruction.

Exact one-run boundary dynamics now prove a separate obstruction: zero
and maximum bulk digits are absorbing and force a strictly monotone
constant term. If b-1 is a power of two, every bulk digit eventually enters
one of these cases, excluding every eventual growing one-run boundary
cycle. This includes bases 2, 3, 5, 9, and 17, and does not exclude
constructions with multiple growing runs.

A separate finite graph now decides any specified one-run period, bulk
sequence, and overflow pattern without a boundary-width cutoff. Complete
decisions give minimum period six in base four, ten in base thirteen,
at least eight in base seven and at least 48 in decimal.
The base-four control is recovered automatically and matches all phases
of the stored reference. Every one-run period p with digit growth g and
bulk digit d must satisfy `gcd(2^p-1,b-1) | g*d`. This excludes both
previously unresolved base-six period-twelve patterns. A new independent
audit covers all 4095 patterns: 3237 modular exclusions and 858 complete
graph exclusions. In base six, every possible one-run period is divisible
by four and its growth by five. These are scoped mechanism obstructions,
not general Lychrel nonexistence results.

The endpoint interval is now proved uniformly in the base: every closed
endpoint walk satisfies `p/(1+floor(log2(b))) <= g <= U_b*p`, with
`U_2=1`, `U_3=U_4=2/3`, and `U_b=1/2` for every `b>=5`.
Explicit logarithmic potentials establish both inequalities, and exact
endpoint walks attain both bounds. Bounded potential terms give the same
asymptotic interval for every positive reverse-and-add trajectory; this
does not decide palindrome avoidance or prove that the rate converges.
For an even base and a one-run bulk digit coprime to `b-1`, combining
the upper bound with the growth congruence requires `p>=2(b-1)` when
`b>=6`, rounded up to a multiple of the bulk period. This gives period
at least 18 for decimal bulk digits 1, 2, 4, 5, 7, and 8, leaving the
separate 3/6 orbit outside that bound. A universal seven-step, growth-six
three-digit bulk cycle cannot lift to finite boundaries in any base,
even after repeated traversal; its internally consistent carries do
not overcome the endpoint obstruction.

Endpoint potentials further impose `p/3<=g<=p/2` and exclude base-six
period sixteen. At period twenty, growth must be ten and every endpoint
edge has zero upper-bound cost. Three-digit exterior blocks reduce the
182 aligned endpoint patterns to the two alternating patterns. An exact
affine induction then proves that every wider block has arbitrarily long
opposite zero/five runs at matched depths, contradicting a common constant
bulk. This first raised the lower bound to 24. At period 24 with
growth ten, every candidate endpoint walk has exactly four unit-cost
edges. The original exterior-block calculation excluded boundaries
fitting 32 digits per side in every phase. Its unrestricted width-32
exterior graph remained nonempty and width 33 exceeded the candidate cap.
The later [deferred-cut searches](docs/one-run-frontiers.md) exclude
period 24 and every remaining case through 44 at all finite widths.
Base-six one-run families now require **p>=48**, with `4|p`, `5|g`
and `p/3<=g<=p/2`.

The arbitrary-degree explorer checks 7,814 distinct three-run/four-run
polynomials. Its six certificates all enter known quadratic tails after
resampling. An invariant constant-drift theorem rules out eventual scaled
returns for 5,504 of the 5,572 initially unclosed cases. Following all 68
remaining inputs through 128 transitions excludes 17 more by that theorem;
51 remain unresolved. Increasing finite parameter bounds supplies no
infinite claim about a fixed seed.

The coefficient engine also handles arbitrary fixed repeated words,
including leading zeros, using rational block carries and exact base-digit
reversal. A search of 7,804 two-word templates in bases 3, 4, 6, 10, and 14
certifies four predecessors, each entering the known base-four polynomial
`320q^2-20q` after two steps. There are 4,729 identically palindromic cases
on their reported domains and 3,071 unclosed after 32 steps. The result
adds a reusable exact reversal method, without a new recurrent mechanism.

A separate periodic-carry theorem explains the two-digit case in every
base. If both outermost growing interiors have digit periods dividing
two, an overflow followed by one further step makes both interiors
constant. Thus a positive-growth return cannot retain genuinely
two-digit periodic outer words. The complete width-two recurrent graph
has `oddpart(b^2-1)+3` states; every nonconstant component has zero growth.
Three-digit bulk graphs evade this obstruction. Synchronizing their
overflow labels with actual endpoints selects 9,852 templates in bases
2--7. Exact exploration leaves 6,554 unclosed after 32 steps and reaches
an identically palindromic phase in 3,298, with no certified new return.

Exact exterior-to-periodic carry matching now gives stronger three-digit
exclusions without any temporal-period or intervening-word bound.
The compatible graphs are acyclic through common exterior widths 8, 7,
3, 4, 2, and 2 in bases 2, 3, 4, 5, 6, and 7, respectively. Both
outermost periods must divide three, at least one interior must remain
nonconstant, and both exterior boundaries must satisfy the width bound
in every recurring phase. Wider boundaries are unresolved. An exact
center map and polynomial conversion are available for future surviving
interfaces; a known binary family passes this synthesis as a control.

Unrestricted local projections give a separate arbitrary-boundary
result: sixteen of the 42 positive nonconstant width-three bulk
components in bases 2--7 have acyclic products with exterior blocks
of width at most four. Their 198 bulk states cannot occur in such
returns regardless of the actual boundary widths. The other 26
components remain open. Full transient exterior graphs also show that
strict overflow alternation lasts at most seven steps in base three
from six digits onward, and at most eleven steps in base four from
four digits onward. These local-language obstructions contain more
information than a mean-growth comparison.
Complete short-block potentials separately improve asymptotic digit
growth bounds to [1/2,4/5] in base two, [5/9,5/8] in base three, and
[1/3,3/5] in base four, for positive trajectories continued through
palindromes. The endpoints are sharp for the necessary local graphs;
attainment by actual infinite trajectories is not asserted.

For binary fixed-boundary returns, equality in the minimum growth
bound `g=p/2` is now classified at arbitrary boundary width. Exact
induction gives six recurrent alternating-overflow exterior states at
every width m>=4; coherent extension through two additional layers
leaves only two states, whose outer tails are constant. Hence genuinely
nonconstant periodic outer interiors require even p and `g>=p/2+1`.
For one added three-digit word on each side, the first remaining
period/growth pairs were `(8,6)` and `(10,6)`.
The remaining binary bulk components survive overflow-only exterior
products at every finite width, so that filter cannot settle them.

Complete temporal digit/carry constraints now exclude both pairs at
arbitrary boundary width, outer word period, and center. Advancing radially
through all temporal phases produces complete acyclic graphs with maximum
exterior widths six and eight respectively. Independent reconstruction
checks 714 states and 695 edges including a genuine alternating positive
control. Thus a nonconstant period-three return cannot add only one copy
per side.

The two-copy targets `(16,12),(18,12),(20,12),(22,12)` are now also
excluded at arbitrary exterior width and center. All 26 complete graphs
are acyclic; independent reconstruction checks 713,124 states and
731,998 edges. Their maximum compatible exterior widths are 7,11,8,20.
Hence a nonconstant period-three outer structure must add at least
three copies per side. The next targets have growth 18 and periods
24,26,28,30,32,34. Aggregate carry-count identities are derived, but
explicit nonmonotone edges prevent the proposed scalar rank from
settling all periods.

Phase-labelled recurrent exterior graphs give a stronger binary
restriction without fixing the temporal digit period. If an infinite
positive binary trajectory has eventually periodic overflows with
least period at most 18, those overflows must alternate. All 126
admissible nonalternating schedules are excluded by complete graphs;
the independent audit checks 166,042 candidate states and 270,033
carry-labelled edges. All cycles are retained, including those longer
than the overflow period, so the theorem also allows nonperiodic digit
states. For stabilized returning families the minimum-growth theorem
then forces constant outer interiors. Period-20 and period-22 probes
are preserved separately and are outside the certified theorem.

A parameterized proof now excludes the entire overflow family
`11(01)^k` for every k>=0, without a period cutoff. At width three,
the exact sixteen-state ordinary-pair relation satisfies `A^4=A^3`;
all k>=2 pulse graphs consequently have the same unique recurrent
pulse prefix. A universal lower bound after compulsory overflow and
an exact inverse `01` lemma force every wider pulse prefix to
`(2^m-6,3*2^(m-2)-1)`. Its coherent radial words are the 2-adic pair
`(-6,-3)`. One complete pulse segment would change the low word to
`-3*2^(k+3)`, contradicting the next pulse even modulo four.
A diagonal-limit argument covers actual trajectories with nonperiodic
digits. This excludes one optional overflow per pulse interval at
every period. The extension to multiple pulses now handles two further
unbounded classes.

Write A=`01` and D=`11` for two-step overflow words. If an infinite
binary trajectory eventually has isolated pulses
`D A^k0 D A^k1 ...`, with every ki>=1, then ki must tend to infinity.
Thus optional overflows have density zero and digit length divided by
elapsed steps tends to one half. The proof allows nonperiodic digits
and unbounded gaps; it does not construct such a sparse-pulse trajectory.
An infinite tail `D^2 A^k0 D^2 A^k1 ...` is impossible for arbitrary
positive gaps. Exact positive-power closure and recurrent endpoint
lifting settle these statements, without restricting intermediate pair
states. Together with `D^3` having no width-three path, they exclude
every periodic `D A^k D A^l`, k,l>=0. These homogeneous-cluster results
alone require a remaining nonalternating periodic candidate to mix
singleton and double D runs and contain at least three optional
overflows per repeating pair word; the mixed theorem below strengthens
that count to four. A saved
width-seven mixed local cycle demonstrates why the two separate
language exclusions cannot simply be combined.

A two-phase macro graph now excludes the entire mixed tail
`D A^k0 D^2 A^l0 D A^k1 D^2 A^l1 ...` with every gap positive,
without a bound on gap size or any assumption of digit periodicity.
The complete recurrent graph becomes empty at exterior width 27.
Independent reconstruction checks 21,564 candidate vertices, 194,395
macro edges, and 3,222,984 positive-closure visits. The initially capped
attempt is recorded separately and supplies no exclusion. Combining
this theorem with the earlier homogeneous-cluster exclusions raises
the minimum optional-overflow count in any remaining nonalternating
periodic pair word to four. Other mixtures, including repeated cluster
types, remain open.

The next binary order `(1,1,2)` has an exact
[necessary normal form](docs/binary-three-cluster-normal-form.md).
For any infinite tail `D A^a_i D A^b_i D^2 A^c_i` with independently
varying positive gaps, eventually `a_i=b_i=1` and `c_i>=4`. Complete
positive-gap closure and a sparse control graph give the same recurrent
boundary sets. The three cluster starts have forced exterior prefixes,
and the asymptotic digit-growth upper bound in this language is 7/10.
The recurrent graphs remain nonempty; neither existence nor exclusion
of this language is proved. Remaining periodic words with four optional
overflows consequently have form `(DA)^2 D^2 A^k`, k>=4.

A conditional [zero-buffer barrier](docs/binary-zero-buffer-barrier.md)
explains a possible route to longer gaps. If a binary integer of length
at least 2m has low m-bit block 6 and high block `3*2^(m-2)`, m>=16,
then its next pairs are `DADADD A^floor((m-14)/2)`, regardless of the
middle. An exact shadow recurrence and a carry-independent precision
lemma prove the bound at every width. No mechanism forcing the buffers
to deepen along a recurrent trajectory is known. Empty-middle examples
reach a palindrome in one addition, so the condition supplies no
nonpalindromicity certificate. An
[independent review](docs/binary-zero-buffer-barrier-review.md) checks
the all-index algebra and the final-pair precision boundary.

An arithmetic extension of the outer construction gives infinitely many
bases `b_0=26, b_(j+1)=4096*b_j+14490`, with exact shortest prefix
width `8+12j`. These pass the earlier elementary core congruences.
Nevertheless, a complete 48-state symbolic graph excludes the required
four-half-step returning core for every `b>=154, b=26 mod128`, at every
core width. The positive exception is base 26. All later members of the
new outer family therefore fail this core architecture. The independent
checker reconstructs all 12,288 carry choices over the unbounded base
domains; no numerical base sample establishes the theorem.

Repeating one simple carry cycle at one position of a width-fifteen
accepting path gives 245,322 distinct controlled templates. The complete
classification now has 369 numeric-state loops accepting at their
original base for every repetition, and 244,953 templates accepting
only before insertion. The final fifteen cases are resolved by conic
divisibility, complete modular orbits, and odd-prime matrix lifting.
No template generates a different accepting base at any repetition
count. Mixed or nested excursions and changed prefixes or suffixes
remain outside this theorem.

Complete symbolic graphs also exclude eight additional dyadic base
progressions, alongside the earlier `26 mod128` class with its one
exception. They contain 643 states and 661 edges, including every
finite exceptional branch. The independent validator checks 164,608
carry choices. Together with the elementary modulo-three obstruction,
these progressions give core-base upper asymptotic density at most
17/192. The remaining residues are not classified as accepting, and
the bound is not asserted to be attained.

Constant-center insertion is now classified in every even base, including
nonunit and zero centers. In base 1634 the factors 23 and 71 give exact
quadratic-character obstructions, preserved by continuing buffer maps.
A fixed-fringe, same-center return valid for every sufficiently long
center has period divisible by 628705 when the center is a unit modulo
1633. If any member matches the seed residue, every center type requires
`385*1633/gcd(x,1633)` to divide the period. These necessary conditions
exclude short periodic buffer constructions. A separate 128-map nonseed
continuation has the correct residues throughout but gives no stronger
depth-three ancestry counterexample and no infinite survival result.

The [uniform one-step predecessor theorem](docs/odd-stationary-preimages.md)
now describes `Pre(S)` in every odd base admitting a stationary Q root.
Each radial position contributes one binary choice; only disjoint
critical triples constrain the choices. With q critical phases and
L pairs, the exact language size is `5^q * 2^(L-3q)`. The proof also
gives uniform merging center boundaries and a parity obstruction to
direct S entry from width 2L-1. Iterated critical preimages remain open.

The [second-preimage strip theorem](docs/odd-repeated-preimage-strips.md)
now bounds the alternating bit height by **-1, 0, or 1** in every such
odd base. An exact NFA for `Pre(Pre(S))` has at most 192 states per
spatial phase, independent of base magnitude and root length. Carry
switching is confined to at most twelve modular-coordinate landmarks.
The [exact integer-strip refinement](docs/odd-live-preimage-strips.md)
proves that a second carry switch has no successor. Except for the final
base-five boundary, complete paths have no such switch and satisfy
rho=r+m*h exactly. For b>5, only the critical reference phases and their
immediate successors can switch first carries: at most four positions.
The exact NFA bound there improves to 160 states per phase, or 320 with
intermediate avoidance.

The [deeper transfer controls](docs/odd-deeper-preimage-transfer.md)
show why this cannot be extrapolated unchanged: an actual three-map
base-51 orbit violates the three-height strip, and a separate necessary
fourth-preimage path switches outside the old twelve landmarks. Complete
third-layer controls in all 38 critical positive odd bases through 1001
leave only 5,51,767 nonempty in that range. Uniform bounds on inverse
depth and universal critical entry delays remain open.

The [replacement depth invariant](docs/odd-depth-transfer-invariants.md)
uses two integer heights and the parity of a lower-layer quotient to
handle every fixed inverse depth d. Its exact NFA has a per-phase bound
polynomial in stationary-word length L, with degree (d-2)(d-1), independent
of the base magnitude. In every qualifying b=1 modulo 4 above five,
first-carry rigidity improves the degree to (d-2)^2. The omitted quotient
parity has explicit accepted-prefix counterexamples. These are fixed-depth
complexity bounds, not a proof that inverse layers eventually vanish.

The [new pulse reduction](docs/odd-rigid-depth-pulses.md) uses completion
of the second-predecessor path to eliminate every nonzero height except
isolated signed pulses at the at most two critical sites. Every subset
of those sites has an explicit necessary-prefix realization. Third
avoidance is exactly the union of double-predecessor languages of the
at most three nonstationary pulse words. A reachable base-1205 prefix
refutes a tempting exact third-height lift; the modular lift remains
valid. Necessary prefix realizations do not provide finite centers.

The [uniform double-preimage obstruction](docs/odd-pulse-double-preimages.md)
now closes that favorable-class third-avoidance question for all bases,
without a numerical cutoff. After the first selected pulse, every
continuing path has an odd normalized height. Transient endpoint
switches die, other switches hit forbidden modular landmarks, and the
root or complementary root blocks completion before another pulse can
reset the parity. Thus `Pre^d(S)=Pre^2(S)` for all d>=2. Reached-prefix
quotient defects remain valid and are retained; finite central closure
and the separate b=3 modulo 4 class require further work.

The [independently certified base-767 result](docs/base767-growth.md)
proves `S-depth k>=1 => initial_width>=132+129(k-1)`, excluding all
finite-center stationary growth cycles there. Its necessary prefix
basin has a nonempty width-131 boundary, but four exact finite entry
languages prove that no such source ever reaches S. This strengthens
the earlier scout's threshold and documents why prefix candidates
alone cannot establish a realizable center.
A [sharp-delay family](docs/base767-sharp-delay.md) shows that the
three-map delay is genuine: a fixed 66-pair exterior around any positive
number of repeated central digits 142 first reaches S at exactly time
three. Its minimal possible initial width is 133. This constructs
arbitrarily wide finite transients, not an infinite surviving seed.

In base 122, [the selected critical head's complete basin](docs/base122-head-basin.md)
proves that its occurrence times form one interval: departure is
permanent. Any occurrence requires initial width at least 34 and first
entry by time four, with an exact witness attaining four. Therefore
infinitely many occurrences of this head already force permanent
critical-center dynamics and are equivalent to raw-core persistence.
A nonstationary center cannot bypass that difficulty by repeatedly
leaving and reentering this head.

The [compatible temporal-head theorem](docs/compatible-temporal-heads.md)
also forces A from any successful two-map return of the first 50 pairs,
or three-map return of the first 36 pairs, with no center-width bound.
For an infinite base-122 Q orbit, coordinatewise eventual period two or
three therefore forces eventual A and raw-core persistence. In base 26,
complete carry graphs instead
admit nonstationary period-two necessary rays. Their finite centers remain
unresolved; a declared bounded scout is separate from the graph proof.

The [complete period-four analysis](docs/compatible-higher-periods.md)
changes the base-122 picture: its 10,764,699-state graph admits primitive
period-four necessary rays. Outside the old critical-head alternative,
there are exactly four such infinite necessary rays, related by temporal
rotation. A finite-prefix bound extracts their exact four-phase heads and
alternating center states from actual sufficiently long prefix returns.
Digit complementation turns that center problem into one partial map
with a stationary eight-pair padding word. A persistent finite center
would embed into Q, but neither such a center nor a corresponding
coordinatewise periodic actual orbit has been constructed.
Keeping both terminal carries gives a broader map, and one sixteen-digit
padding block embeds its trajectories into the narrow map. Infinite
finite-seed existence is equivalent between these center systems at
unrestricted width. The [return residue proof](docs/base122-center-return-residues.md)
gives exact modular filters for cycles with arbitrary positive block
counts: a one-block return requires residue 95 modulo 121, and odd-width
return centers also require residue 112 modulo 123. Separate producer-only
censuses through width five find no selected return in either domain;
the longest broad lifetime is 263 maps. These finite results do not
settle greater widths.

The [recurrent-center refinement](docs/base122-recurrent-centers.md)
replaces sixteen-digit padding by the twisted eight-digit operation
`U(C)=P[J(C)]`, P=(199,109,129,116), with U squared equal to the full
stationary block. It proves infinite persistence equivalence for each
fixed padded seed. Finite broad lifetime L gives narrow lifetime between
L+1 and L+27. A complete 1,929-state escape quotient and 86,097,312-source
census combine to give the [width-fourteen bound](docs/base122-combined-bounds.md).
All selected mixed broad return cycles through width seven are excluded;
at widths eight and nine, cycles with total half-block count not divisible
by ten are excluded. Counts divisible by ten, and especially 110, retain
distinct modular exceptions.

The [23,025-state image automaton](docs/base122-center-images.md) recognizes
exactly the residual centers C for which U^k(C) is an actual broad-map
image, for every positive k. It retains the middle digit and closes both
carry rows. A width-twelve eight-map edge is literally realizable, but its
source fails this language and therefore cannot lie on any selected
positive-half-block cycle. Its target passes the image test, illustrating
why image membership alone is not a persistence proof.

The [full base-26 center boundary](docs/compatible-center-returns.md)
retains both second-addition overflow branches. Their union gives exact
alternating maps F0=12M+h+R(h), h=c+R(c), and F1=h+R(h), h=c+R(c)+1,
with only the respective first-sum domain h<M. The selected two-pair
heads and eleven-pair blocks transport these maps at every finite width.
Any cycle of actual center returns with positive, possibly different
block counts would yield an infinite Q orbit. Modulo 25, a cycle whose
total block count is not divisible by five requires the center value
to be 2 modulo 5 in phase zero or 0 modulo 5 in phase one. Odd-width
return centers must additionally be 0 or 12 modulo 27. No cycle is
constructed: all 8,010 radial sources through width four terminate,
and the larger bounded SMT queries return unknown. The earlier
second-overflow-one scout covers a strict subdomain of this new search.
At unrestricted width, however, one eleven-pair block embeds every broad
orbit and every growth-return edge into the narrow system, adding 22
digits. Infinite finite-seed existence is therefore equivalent for the
broad, narrow, and exactly stripped A/B center systems. The distinction
between their bounded search domains remains essential.

The [base-26 exterior reduction](docs/base26-recurrent-centers.md)
proves a sharp six-map forcing threshold for the narrow exterior 16/20
and strips it exactly from every positive-block fixed growth return.
An actual width-five, 22-map witness has a changing second pair with
equal endpoints, preventing a repeated one-symbol rigidity argument.
For the broad maps, every hypothetical infinite exterior trajectory
enters a ten-vertex recurrent component within three maps, leaving
five possible symbols at each phase rather than one forced pair.

## Computation and scope

CPU workers process independent seeds. Traces and single-seed pattern
searches retain all requested states, so their memory use grows with the
total trajectory size. This is an auditable research implementation, not
a billion-step execution engine. GPU access in the current WSL environment
was blocked by the operating system; no GPU performance was measured.

The base-122 twisted-padding cycle route is now excluded at all widths.
The next center targets are actual persistence with bounded padding rank,
nonperiodic limiting behavior, and the critical-head raw core. Odd-base
work now realizes every interval intermediate in actual finite centers,
gives infinitely many b=3 modulo 4 examples with three-map first entry,
and proves an all-width depth bound for every stationary-positive odd
base `b>=51` at valuation two, across all critical-site counts. Base 3507
has exact minimum width 1391, actual four-map first entry, and the
all-width bound `n>=1391+1388(d-1)` at valuation three. The one-critical valuation-three coupled-row branch now has a sharp
universal five-row obstruction, with base 224691 as its unique fourth-row
exception. Its finite centers now close the proof of minimum width 148308
and the bound `n>=148308+148303(d-1)`, with actual five-map entry attained.
Finite-center closure in other valuation-three bases and the two-critical
completion remain open.
The third reset after an earlier critical site and the
unrestricted four-edge predecessor exclusion are now proved for every
qualifying stationary-positive, two-critical, valuation-two reference,
with no modulus cutoff. General deeper avoiding languages and maximum
entry delays at other valuations remain open.
Correlated recurrent interfaces in other compatible bases remain useful.
Base 26 has equivalent broad, narrow,
and stripped center formulations at unrestricted width, while their
finite search domains differ. The second-layer three heights and four
critical interface sites are proved; their unchanged extension to deeper
rows is disproved, and the two-coordinate dyadic lift supplies a correct
replacement without proving universal termination.
Stationary S growth cycles are excluded in every odd base through 201
that admits the root word; general Q termination remains open. The critical-tail reduction
retains the complete raw-core persistence problem. In base four, all
normalized periods have collapsed to the exact two-map growth language.
Complementary transport into P still requires an
encoding beyond uniformly bounded radial heads. These targets preserve
the distinction between Q and ordinary reverse-and-add.

Earlier unresolved directions include all-index arithmetic for the nonpositive seven-edge
support and longer suffixes after the dyadic exits, the remaining
two-anchor region n,m>=3 and |n-m|>=17 with
n=0 or 2 modulo three, arbitrary-length
mixed excursions or changed backbones, and further accepting base
structures. The complete all-base classification still stops at core
width 17. Literal affine-state keys have an infinite graph on the root
cylinders; the new accelerated chain description does not classify the
whole graph beyond the classified short suffixes. Arbitrary-gap binary exterior graphs
also remain nonempty at every width. The exact middle recurrence must
now be controlled across unboundedly many varying returns, allowing the observed
finite depth decreases. The fixed prescribed width-seven return has a
uniform bound of 29, while the remaining `(DA)^2 D^2 A^k`
language, k>=4, its variable-gap version, and more general cluster orders
remain open;
nonconstant three-copy targets must evade the period-18 restriction.
Base-six one-run periods from 48 onward still need analysis.
For the unresolved `021`
plateau, the counterexamples require a stronger seed-specific invariant
than fixed predecessor membership with stable endpoints and the two
basic seed residues. The residue selector resolves ancestry only with
maximal history. A closed
radial update rule and the sharp image-class decision-depth bound
between three and eight remain open (drive one is now at most seven);
the core return radius-six problem also remains open.
The periodic-word engine supplies a route beyond constant-digit interiors.
Any proposed infinite proof must keep one fixed parameter domain valid
for every step. More certified predecessors of a known orbit are
distinguished from a new recurrent structure.
