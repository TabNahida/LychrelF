# Independent review of the valuation-three exceptional-memory theorem

## 1. Verdict and scope

I reviewed the [new theorem](odd-valuation-three-exceptional-memory.md),
its exact validator and saved report, and the frozen local, lifted-memory,
signed-potential, and exceptional-gap proofs on which it builds. I found
no unresolved mathematical gap in the final stated result. The review
requested two wording repairs before binding the final package: the
starting critical site is the first one, and an accidental punctuation
character in the discussion of gap-two events was removed.

The conclusions are the signed correction bound
`|Z_j|<=floor((j-2)/3)`, its frontier and total-memory consequences,
and the stronger uniform `O((j-2)^(2/3))` bound for the correction on
a nonrepeating critical unit reference segment. They do not prove a
sublinear formal-memory bound or extinction of the complete P1 tail.
The frozen base-3507 complete triple predecessor remains an obstruction
to universal double or triple P1 extinction.

The [review report](../results/odd_valuation_three_exceptional_memory_review.json)
binds the final theorem, validator, report, and their source files. The
[review companion](../scripts/review_odd_valuation_three_exceptional_memory.py)
reconstructs the changed two-column prefix by solving for the input
symbol directly. This is a separate implementation from the package's
sum/difference inversion. It does not replay a historical root search,
rerun a historical producer, or scan a range of bases.

## 2. The changed seed and the signed potential

At phase two, `r=2m-1` and `rho=(m-1)/2`, so
`2rho=2r+1-3m`. Thus `s_2=1,h_2=-3` is correct even though the
outer first carries changed from `10` to `00`. Complete direct-input
inversion on the unbounded integer domain `m=8t+1,t>=3` produces
4,4,8 raw rows at phases 2,3,4, with 8 and 16 edges. The normalized
values are respectively `(m-1)/2`, `(m+5)/2`, and the two values
`(m-15)/2,(3m-15)/2`. Every parameter domain is the entire half-line,
and every edge has switch zero. All three layers are strictly interior.

The inner alphabet omits output `2m`. An exceptional source followed
by an exceptional target would require output `2m`, `-2`, or `4m+2`,
so two consecutive switches are impossible. This proves only a gap of
at least two. For a positive switch, `E=1,f=0`; digit legality gives
`u+v>=b-e` and `u+v<=b-1`, forcing `e=1,u+v=b-1` and target
`rho'=b`. For a negative switch the corresponding bounds force
`e=0,u+v=b-1` and `rho'=-1`. The exceptional fibers then force the
successor low carry on the next zero-switch edge. This verifies every
transition type in the necessary automaton without a freedom assumption
about the remaining carries.

At phase four the starting potential is zero or one. The 16 edge
inequalities telescope to `3A_n-n<=2`; carry complementation is an
automorphism of this necessary graph that negates every switch, so the
same inequality holds for `-A_n`. With `n=j-4`, the bound is exactly
`floor((j-2)/3)`. Phases 2,3,4 are supplied by the separate prefix
audit. The graph is a relaxation, which is sufficient for an upper
bound; no relaxed path is claimed to lift to a full root history.

For fixed memory, successive odd heights change `rho` by `m`. Since
`2m+2<3m`, the legal normalized interval contains at most three such
values. Multiplying by four first-carry choices, two low-carry choices,
and at most two high-carry lifts gives the stated frontier bounds.

## 3. Unit coordinates and order equality

Critical membership equates `5/2` and a unit multiple of `3/4`
modulo `N`. Taking gcds yields `gcd(5,N)=gcd(3,N)`; these common
gcds divide both 5 and 3, so both are one. Thus the actual reference
orbit is a unit orbit, and its coordinate period is `ord_N(-2)`.
This argument does not apply to an arbitrary locally specified reference
that has not been connected to a stationary root containing a critical
site.

For `N=13 mod 32`, the Jacobi supplementary laws give both
`(2/N)=-1` and `(-2/N)=-1`. Applying these multiplicative characters
to the order equations shows that both orders are even. If the orders
are `r` and `ell`, evenness gives `(-2)^r=1` and `2^ell=1`, hence
`ell|r` and `r|ell`. This proof is valid for composite N, and actually
needs only `N=5 mod 8`. It does not infer antipodality or reuse any
valuation-two prime-support condition.

## 4. Centered gaps, zero exclusion, and the weighted count

From `2w=2r+c+2d+3` and the displayed output formulas, direct
substitution gives exactly the two delta expressions in the theorem.
The constant contribution from centering is 18 and
`4(b+1)=-10 mod N`; keeping both constants yields the stated
recurrence. All Boolean choices give `|delta_even|<=14` and
`|delta_odd|<=13`, so relaxing realizability of those choices is safe.

For consecutive exceptional visits, all intervening switches vanish
except the final one. The geometric sum is
`4*(-1)^k*(2^k-1)w_a`. Substituting `q_(a+k)=-5z_(a+k-1)` into
the iterated recurrence gives precisely
`A=-(-1)^k*q_(a+k)-q_a-(-1)^k*H`, with `|A|<=14k+10`.
Ordinary boundary contacts do not affect this calculation.

When `k<L=ord_N(2)`, the coefficient has gcd `d<N` with N. A unit
starting coordinate excludes the integer right-hand side zero. Only
the `2*floor((14k+10)/d)` remaining nonzero multiples of d need be
counted, each with d possible residue solutions before restricting to
units. This proves the capacity `28k+20`. The complete-return controls
correctly retain zero as possible when `k=L`; they are not cases to
which the short-gap capacity theorem is applied.

Nonrepetition converts a coordinate capacity into a bound on starting
phases along a path. Consecutive gaps are disjoint in elapsed length,
so `sum k*e_k<=n`. Charging every gap its length divided by `K+1`
and adding the missing positive weight only for `k<=K` proves the
weighted inequality. The polynomial sums vanish at K=1 and have exact
successive differences `28K+20` and `K*(28K+20)`; these establish the
closed formulas for all integer K. Clearing the positive denominator
`K+1` gives the stated W identity. No assumption `K<L` is needed,
because capacities beyond actual gap lengths only add nonnegative
terms. Optimizing this quadratic-plus-reciprocal bound gives the claimed
uniform order of growth for E and hence for the signed correction.

## 5. Verification boundary

Run the focused review audit with

```sh
python3 -B scripts/review_odd_valuation_three_exceptional_memory.py
```

It checks the package source bindings, reconstructs every saved prefix
edge and layer through a separate direct-input inversion, checks the
potential and exact polynomial records, and preserves all 2269 frozen
direct bindings before and after its work. The Jacobi/order proof,
centered-gap derivation, and weighted counting proof are mathematical
review conclusions, not conclusions inferred from finite samples.
The author already checked 96 recurrence identities, 20 selected unit
congruences, and five complete-return controls; this review inspects
their code and saved records without describing them as a new scan.
