# Complete numeric closure of the positive-norm six-edge branch

## 1. Exact scope

The [six-edge support theorem](suffix-six-support.md) gives necessary
base bounds 96963 and 14529 for odd and even center forms whose norm
polynomial has positive leading coefficient. This note completes all
digit checks required for that branch, over every legal hierarchy index.

Exactly four positive-leading six-edge occurrences accept, all in base
two: at n=0 the odd width-15 value 2225, even width-14 value 1201, and
odd width-15 value 2705; at n=1 the even width-16 value 4465.
The first three fixed-width cores already occur at five edges under
a different hierarchy/suffix decomposition. The fourth is new to the
at-most-five suffix list; it is not claimed to be a new ordinary seed.

The full numeric audit covers every base `b=2 modulo16` up to 96963
and every legal hierarchy index at each such base. It finds eight
acceptances in total, including four from the nonpositive branch:

| n | Base | Center | Width | Core value | Norm leading coefficient |
| ---: | ---: | --- | ---: | --- | ---: |
| 0 | 2 | Odd | 15 | 2225 | 31236587520 |
| 0 | 2 | Even | 14 | 1201 | 2594734080 |
| 0 | 2 | Odd | 15 | 2705 | 5579243520 |
| 1 | 2 | Odd | 17 | 8561 | -7278458880 |
| 1 | 2 | Even | 16 | 4465 | 1972193280 |
| 1 | 2 | Odd | 17 | 9521 | -5177210880 |
| 1 | 2 | Even | 16 | 5041 | -1511454720 |
| 1 | 52866 | Even | 16 | See complete certificate | -1683534720 |

The base-52866 value is

```text
930569594377684850126154726889187564024701667122234060803319776243282063545.
```

It is a known core from the previous width-17 classification. Its
failure under the existing outer-shell criterion is unchanged. No
ordinary Lychrel family follows from this bounded numeric rediscovery.
Leading zeroes are retained in binary cores; these are fixed-width
internal words, not necessarily canonical integer numerals.

## 2. Why the numeric domain is complete for the positive branch

For a canonical center form `(a,c,d,e)`, put

```text
H=4a^2+2ac+4c^2, J=15d+2a+8c, K=15e-2a-8c.
```

The necessary inequality is

```text
8*(J*b+K)^2-H*(8*b^2+29*b+38) <= 0.
```

The prior exact-extrema certificate proves that every odd form with
`J^2>H` has base at most 96963, and every even form with `J^2>H`
has base at most 14529. These bounds include all attainable offsets,
with every d-column minimum and maximum independently reconstructed.
The present audit takes the larger bound for both parities; this
overcoverage cannot omit a positive-leading center.

The [dyadic chain theorem](dyadic-chain-acceleration.md) gives all legal
starting parameters:

```text
b>=2, b=2 modulo16,
0<=n<=floor((v2(8*b^2+29*b+38)-4)/2).
```

Enumerating exactly those pairs up to the proved bound produces 8083
pairs; the largest encountered n is six. Six is a consequence of
the finite proved base range, not an assumed index cutoff. The numeric
audit has no independent index, digit-frontier, or state-count cap.

## 3. Full digit frontiers and path coverage

At each pair, start from the exact rational hierarchy state, whose
coordinates must be integers. At the first edge enumerate all sixteen
permitted first-exit carry states; at each later edge enumerate all
256 carry states. Solve the original scalar digit columns and retain
an edge only when every digit is integral and lies in `[0,b-1]`.

At the sixth edge apply both genuine center tests. For an even center,
the last carry pairs must match the reversed prior carry pairs, the
remaining mirrored carries must agree, and the two endpoint digits
must agree. For an odd center, derive its middle digit and check both
mirror carry equalities and the final center equation. The certificate
stores every resulting accepted word and its complete integer core.

Each of the 48498 layers saves its complete frontier's ordered hash,
state count, and incoming edge count. In every layer the edge count
equals the state count, so no two retained edges merge. Induction
from the single initial state proves that each retained state has
exactly one history. Thus retaining one path per state loses no
accepted word, not merely no accepting state. There are 194573
frontier states in total, counted across all layers and parameters.

For every accepted word, independently reconstruct the full fixed-width
digits and check the two defining half-steps by integer reversal.
The resulting core identity is the same four-half-step return used by
the frozen architecture. The saved leading coefficient is recomputed
from the word's canonical residual, not inferred from its base size.

The independent validator imports no new producer logic. It reuses
the frozen raw-column verifier, whose edge calculation differs from
the producer's eliminated digit expression, reconstructs every layer,
and verifies every core witness. It also checks the exact legal-pair
set and all source bindings to the prior support and chain proofs.

## 4. Remaining nonpositive work

The four observed nonpositive acceptances do not close that branch.
The support certificate contains 10719007 nonpositive affine forms,
and their possible integer bases have no bound supplied by this numeric
audit. Their remaining signed divisor targets and recurrence orbits
must be settled separately. In particular, one must not infer that
96963 is a bound for all six-edge forms or that the eight-row table
is already the complete all-base six-edge classification.

The exact forms of the observed nonpositive cases are

```text
(2339,-16286,9030,-18060),
(2339,-16286,7110,-14220),
(-8143,2902,-990,1980),
(-8143,2902,-34,9154).
```

The three first rows accept at n=1, b=2, and the fourth at n=1,
b=52866. They are positive controls for the separate unbounded
arithmetic reduction. The complete bounded frontiers can be reused
there without rerunning an identical domain.

```bash
python3 scripts/certify_dyadic_six_numeric.py
python3 scripts/validate_dyadic_six_numeric.py
```
