# The twelfth decimal record, with all certificate hypotheses discharged

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Let $H(n,t)$ count palindromes at positive times through $t$, and let
$H_0(n,t)$ also count the starting term. Iterate after every visit.
The map is $T(n)=n+\mathrm{rev}_{10}(n)$ in decimal.

For **every positive integer** `n`, [ExactRecords.lean](ExactRecords.lean)
proves `FourPhase.Prefix.Exacts.classification`.

```math
\begin{aligned}
H_0(n,52)=12 &\iff n \text{ is a placement},\\
H(n,53)=12 &\iff T(n) \text{ is a placement}.
\end{aligned}
```

A placement is a palindrome made entirely of copies of `10001` with
19 or at least 21 zeros between successive copies. One copy by itself
is allowed. Equivalently the distances between starts are 24 or at
least 26. Distance 25 is excluded. See the inductive definition
[StripWords.lean](../appendix-strip/StripWords.lean). For example
`10000 → 10001` realizes the two records consecutively as starting
terms under the respective conventions.

The [minimum-time proof](../appendix-peaks/README.md) shows that the
twelfth visit cannot occur earlier. This chapter identifies **all**
inputs giving equality. The [separate counting argument](../appendix-equality/README.md)
and [matrix ranks](../appendix-paired/README.md) use the classification.
The Lean theorem above does not assert the generating functions or the
asymptotic ranks.

## The required events

Number the first palindrome `P` as position 1. It equals `T(n)` for
positive time and `n` when counting time zero. The following positions
are forced on every attaining record.

| Kind | Position |
|---|---|
| Palindrome | 1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18, 53 |
| Increase in length | 5, 7, 9, 13, 15, 17, 20, 23, 25, 27, 29, 31, 33, 35, 38, 40, 42, 45, 48, 50, 52 |

The formal `Strict` plan begins **after** `P` and constrains the next
52 additions. In the inclusive setting the step into `P` is virtual.
The absence of growth into `P` for an actual preimage also follows
directly from the [single-step rule](../appendix-hit/README.md) and
the outer digits `10001` of the placement. A growing palindromic sum
would have both its outside digit and the next digit nonzero.

## Forcing the plan

Each leaf of the [prefix model](../appendix-density/README.md) carries
twelve prices. Put `P_0 = 106`, with root caps for positions 1 to 12

~~~text
105  103  101  99  95  91  87  85  83  75  71  0.
~~~

For each possible edge `q → z`, with match bit `M` and growth bit `D`,
check `P_{j−M}(z) ≤ P_j(q) + 2`. In case of equality with an even
source price, require the event `(M,D)` to be the specified one at
position `1 + P_j(q)/2`. The tree has 3,056,688 leaves of depth at
most 18, hence 6,113,376 transitions. Of the coordinate comparisons
374,849 are equalities with even source price. The check uses seven
data bits in each byte. The eighth is a guard against borrowing.
[ExactBytes.lean](ExactBytes.lean) proves the packed shortcut safe.
If it cannot rule out an even equality, the code checks the twelve
coordinates separately.

Reaching twelve within 53 steps leaves no slack between 0 and 106.
To include a starting palindrome, charge its digits on a no-carry
virtual edge. A match can only overestimate a visit. Equality
throughout forces the displayed schedule, and all twelve marks must
be actual visits. See [ExactTrack.lean](ExactTrack.lean). Combining
the checked time certificate and [the spatial proof](../appendix-strip/README.md)
removes the `Valid` premise from the classification.

## Replay from this directory

~~~sh
python3 -I -B verify_prices.py --saved
python3 -I -B verify_prices.py --parallel
python3 -I -B verify_exact.py --saved
python3 -I -B build_table.py stage --jobs 4
python3 -I -B verify_exact.py --work stage --use-table
~~~

Keep all sibling appendices and the original proof ZIP in place.
The first two commands check the certificate independently in Python
and optionally reconstruct it with two C++ builds. The third replays
the full exported proof with two kernels. The last two rebuild the
table in a new stage directory, compile the other modules including
the spatial proof, and run the export checks. This may require hours.
[Prices](prices.json) · [Signatures](statements.txt) · [Audit](formal_audit.json)
