# Complete seven-edge support with prefix-lattice compression

The two seven-edge nonpositive norm bands contain **205,459,104 distinct
affine forms**. Complete support is computed and independently reconstructed
under the unchanged **32 MiB packed-frontier cap**. The essential change is
to retain the coarse lattice of each intermediate prefix and, in the odd
case, condition three input bits before merging the resulting supports.

| Parity | Canonical baseline `(a,c,d,e)` | Free bits | d band, step four | Supported forms |
| --- | --- | ---: | --- | ---: |
| Odd | `(-39589,60466,-60466,-2339)` | 50 | -35430 through -18510 | 167,820,093 |
| Even | `(30233,4678,-4678,8143)` | 46 | -10754 through -2298 | 37,639,011 |

These are affine carry words before checking digits or integer centers.
The [positive-norm package](dyadic-seven-numeric.md) owns the global
column extrema and bounded numeric branch; this package does not duplicate
those global extrema calculations. No seven-edge all-index classification
or ordinary Lychrel existence result follows from support alone.

## 1. Exact domain and the unsuccessful direct routes

For each parity the raw digit equations yield the affine subset sum

```text
(d,e)=(d0,e0)+sum_i epsilon_i*(u_i,v_i), epsilon_i in {0,1}.
```

The producer evaluates the all-zero and single-bit words. The independent
verifier propagates full symbolic expressions through the raw equations.
The resulting 50 or 46 increments are saved with their original indices.
Every increment has `u_i=0 mod 4` and `u_i+v_i=0 mod 15`, so use the
integer lattice coordinates `x_i=u_i/4`, `y_i=(u_i+v_i)/15`.

For `H=4a^2+2ac+4c^2` and `s=2a+8c`, the norm leading coefficient is
nonpositive precisely when `(15d+s)^2<=H`. Integer square roots and the
baseline residue modulo four give the bands in the table. Their widths
are 4,231 odd columns and 2,115 even columns. The exact values are
`H=16106127360,s=404550` odd and `H=4026531840,s=97890` even.

Direct reuse of the six-edge descending-x algorithm exceeds the cap in
both parities. Reversing the original order also fails. Sorting by coarse
dyadic lattice first, without changing bit spacing, completes the even
band with a 22,883,046-byte peak but fails for the odd band. Prefix-lattice
compression alone postpones the odd failure to stage 48 but still exceeds
the cap.

| Failed or comparison route | Odd first failed stage | Even first failed stage |
| --- | ---: | ---: |
| Descending x, unit bit spacing | 21 | 26 |
| Reverse original order, unit bit spacing | 32 | 36 |
| Coarse dyadic order, unit bit spacing | 37 | Completed |
| Coarse dyadic order, prefix-lattice spacing | 48 | Completed |

Splitting the odd d band into two, four, or eight contiguous pieces did
not resolve that stage-48 failure. The remaining possible x displacement,
not just target-band width, controls how many partial rows must survive.
The durable producer replays all fourteen pieces of those three attempts
and saves each failure stage and the first over-cap partial payload. A failed run
returns no certified support. The final method changes the representation
and partitions assignments; it does not raise or reinterpret the cap.

## 2. Coarse prefix lattices and exact bit expansion

Complement a variable with negative x increment: add its original
increment to the baseline and negate its vector. This is a bijection on
Boolean assignments and makes every x increment nonnegative. Order the
remaining vectors by decreasing power of two dividing both coordinates,
breaking ties by decreasing original bit index. This ordering is a
resource choice, not an assumption used in the coverage proof.

After processing i vectors, all y coordinates are multiples of

```text
g_i=gcd(abs(y_1),...,abs(y_i)).
```

Store an x row as an origin o and a bitset B on this coarser lattice:
bit j represents `y=g_i*(o+j)`. Initially every y is zero, handled
separately with `g_0=0`. When a new increment reduces the gcd from g
to h, the ratio `q=g/h` is an integer. Replace each occupied bit j by
bit `q*j` and multiply the origin by q. This is an exact embedding;
the q-1 inserted positions stay zero. The new take branch shifts by
`dy/h`, and merging aligned skip/take branches uses bitwise OR.

The producer performs expansion by a four-bit lookup: each hexadecimal
digit is mapped to q hexadecimal digits encoding the same four bits at
spacing q. The independent verifier uses eight-bit lookup blocks and
the other coordinate. Both transformations are checked against small
exhaustive controls. No interval between occupied bits is filled.

If the target x interval is `[A,B]` and the remaining nonnegative x sum
is S, a partial row outside `[A-S,B]` cannot reach the target and may be
discarded. Induction on skip/take steps proves exact support at every
stage, including the clipped frontier. Prefix-lattice compression only
changes coordinates; it does not alter this pruning argument.

## 3. The eight odd assignment classes

The normalized odd increments with an odd x coordinate are exactly
original indices **2, 8, and 10**:

| Original index | Canonical increment `(u,v)` | Normalized `(x,y)` |
| ---: | --- | --- |
| 2 | `(32572,30233)` | `(8143,4187)` |
| 8 | `(32572,26768)` | `(8143,3956)` |
| 10 | `(9356,-23216)` | `(2339,-924)` |

Condition these three bits to each of their eight possible assignments.
Their contributions are added to the baseline, and their variables are
removed. Every remaining x and y increment is even. Each conditional
run therefore ends on a lattice with y spacing two and avoids the
late fine-lattice frontier that exhausted the unconditioned calculation.

The eight assignment classes are mutually exclusive and exhaustive.
Their affine supports can nevertheless overlap: different assignments
can produce the same `(d,e)`. The final canonical rows embed each
conditional y grid into spacing one and merge with OR. Adding conditional
support sizes would be incorrect. The union contains 167,820,093 forms;
the saved partition records retain their individual support sizes and
all intermediate resource measurements.

The even case needs no conditioned variables. Its prefix-lattice
calculation completes directly and ends at spacing one.

| Measured packed quantity | Odd | Even |
| --- | ---: | ---: |
| Largest producer partition frontier | 9,990,646 | 8,183,508 |
| Final canonical support union | 24,457,007 | 5,535,262 |
| Largest independent transposed frontier | 21,293,236 | 18,946,742 |

Every frontier and each output union separately stays below 33,554,432
bytes. The cap measures packed bit payload, as in the six-edge package.
Python dictionaries, simultaneous old/new frontiers, current expanded
rows, retained output, scalar counts, and serialized JSON are additional
memory. This is not a total-process-memory bound. No table of 205 million
Python form objects is materialized.

## 4. Independent reconstruction and exact comparison

The verifier imports neither the new support module nor its producer.
It reconstructs affine inputs from raw symbolic digit columns, uses the
original signed vectors in reverse order, groups rows by y, and packs
x bits. Its prefix gcd applies to x instead of y. Signed remaining
increments give a minimum m and maximum M for the unprocessed x sum;
partial x outside `[A-M,B-m]` is impossible. Divide those endpoints
by the current x-grid step with exact ceiling and floor before clipping.

The same eight odd choices are exhaustively conditioned, but their
subsequent operation order, signs, grouping coordinate, expansion lookup,
and clipping code differ from the producer. All conditional supports are
merged in this transposed coordinate system. Equality with the entire
saved support is checked by exact 64-by-64 bit-matrix transposition,
not by sampling or by a hash alone. Six successive masked swaps exchange
the row and column index bits of each tile. Small controls verify the
transpose on individual points and arbitrary tiles.

An independent one-dimensional integer recurrence also counts all words
by d. The producer instead forms the packed product
`product_i(1+2^(w*dx_i))`, with `w=q+1` for q free bits. Each coefficient
is at most `2^q`, so fields cannot carry into neighboring coefficients.
Every band column count and the total word multiplicity are compared.
These counts intentionally do not assign multiplicities to individual
two-dimensional forms.

## 5. Arithmetic scale for the next reduction

The first-exit identity `j=d+(2a+8c)/15=0 mod 4` is derived for all
lengths in the [seven-edge positive note](dyadic-seven-numeric.md).
Together with the [primitive conic theorem](suffix-primitive-conics.md),
it yields at length seven

```text
r=j/4, u=(d+e)/15,
Q=12r^2-27ru+18u^2-A,
Zprimitive=25600*Q,
A=8388608 [odd], 2097152 [even].
```

Since `Q=1 mod 3`, it never vanishes. The identity
`72*(Q+A)=(36u-27r)^2+135r^2` and convexity in u bound `abs(Q)` on
each full fibre interval by its endpoints and A. Exact endpoint checks
give 12,430,619,410 odd and 2,555,071,795 even. These are conservative
interval bounds, not claims that every intervening u is supported.

The odd u range is -26637 through 24960, with e from -365321 through
395070. The even u range is -12249 through 11130, with e from -175445
through 169324. Compared with the six-edge case, support is about
nineteen times larger and the trial-factor limit exceeds 111,000.
The six-edge all-prime square-root tables would also grow substantially.
These facts motivate characterizing a new arithmetic strategy before
claiming an affordable complete conic reduction. No conic or digit
classification is included in this support result.

The exact band word totals are 58,598,883,294,059 odd and
3,672,700,489,419 even, summing to 62,271,583,783,478. These words
are drawn from `2^50+2^46=1,196,268,651,020,288` Boolean/parity
assignments. Multiple words can yield the same supported form.

## 6. Reproduction and frozen dependencies

```bash
python3 scripts/certify_suffix_seven_support.py
python3 scripts/validate_suffix_seven_support.py
python3 -m unittest tests.test_suffix_lattice_support
```

The outputs are `results/suffix_seven_support.json.gz` and
`results/suffix_seven_support_validation.json`. Canonical support rows
are `[d, minimum_e, support_bits_hex]`, with bit j denoting exactly
`(d,minimum_e+15*j)`. The artifact includes affine inputs, conditioned
choices, ordered vectors, every prefix resource record, failed and
comparison routes, complete output, word counts, arithmetic bounds,
source hashes, and the frozen resolution checkpoint
`a4c3fbd3b4ea9b0b521c777ee9eeafef507928d35541f44f866bc3ea7464a2ec`.
