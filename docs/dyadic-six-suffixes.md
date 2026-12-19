# Six-edge suffix classification over every base and hierarchy index

## 1. Complete statement

Use the same boundary and dyadic hierarchy as the
[five-edge theorem](dyadic-five-suffixes.md): start at carry `00001100`
after `10001110 -> 00001100` and n additional early loops, and allow
every first edge `0 g 0 f 1 e 0 h`. All later carries remain free,
subject to the actual digit columns and the odd/even center equations.

For every legal n and every integer base, exactly eight occurrences
accept at suffix length six:

| n | Base | Center | Core width | Core value |
| ---: | ---: | --- | ---: | --- |
| 0 | 2 | Odd | 15 | 2225 |
| 0 | 2 | Even | 14 | 1201 |
| 0 | 2 | Odd | 15 | 2705 |
| 1 | 2 | Odd | 17 | 8561 |
| 1 | 2 | Even | 16 | 4465 |
| 1 | 2 | Odd | 17 | 9521 |
| 1 | 2 | Even | 16 | 5041 |
| 1 | 52866 | Even | 16 | See the exact digit word below |

The suffix words, in the same order, are

```text
00001100,01001100,10011101,10011001,00011001,00110110
00001100,01001100,10011101,10011001,01100001,10010011
00001100,01001100,10011101,00011001,00110111,00111111
01001100,10011101,10011001,10011001,00011001,00110110
01001100,10011101,10011001,10011001,01100001,10010011
01001100,10011101,10011001,00011001,00110111,00111111
01001100,10011101,10011001,01110001,11110011,11110011
00011101,00111111,01101110,11011000,11110000,11110000.
```

The base-52866 core, from most significant digit to least, is

```text
13216,3304,7435,10119,40938,10751,45977,40952,
40952,45977,10752,40939,10118,7434,3304,13217.
```

It was already present in the
[width-17 core classification](terminal-core-centers.md). Its failure
under the existing outer-shell criterion is unchanged. A return core
alone does not prove that an ordinary integer has an infinite
nonpalindromic reverse-and-add orbit.

The first three binary rows also occur at five edges, with their first
loop moved into the hierarchy. Removing duplicate decompositions gives
**twelve binary fixed-width cores and two nonbinary cores through six
suffix edges**. The nonbinary bases are 27026 and 52866. The binary
catalogue, with leading zeros retained, is

```text
0001
0010001
0010010001
0001001010001
0010010010001
00010010110001
000100010110001
000101010010001
0001000101110001
0001001110110001
00010000101110001
00010010100110001.
```

These are internal fixed-width words, not a list of ordinary binary
Lychrel seeds. The classification has no base or hierarchy-index cutoff;
its restriction is the specified boundary and at most six suffix edges.
Arbitrary longer suffixes and other return architectures remain open.

## 2. Complementary finite reductions

The [support theorem](suffix-six-support.md) covers all
4,672,924,418,048 affine word/parity assignments and divides their
canonical center forms into complementary norm regions.

For positive leading norm coefficient, the exact attainable extrema
give base bounds 96963 for odd centers and 14529 for even centers.
The [positive-branch numeric certificate](dyadic-six-numeric.md)
reconstructs all 8083 legal `(n,b)` pairs with `b=2 modulo16` up to the
larger bound. Its 48498 layers contain 194573 states. Exactly four
positive-leading occurrences accept. The same finite audit also finds
the four nonpositive acceptances in the table, but by itself does not
bound their branch.

The other region contains exactly 10719007 supported forms. Its
[separate conic reduction](suffix-six-conics.md) supplies every possible integer-center
`(n,b)` pair over all nonnegative n, without choosing an index cutoff.
It leaves 2400 candidate forms at 739 distinct pairs. The largest
candidate base is 192066, and 74 pairs lie above 96963. These are
consequences of the arithmetic reduction, not imposed bounds.

Full digit reconstruction of all 739 conic pairs covers 4434 layers
and 18001 states. It has exactly the same eight accepted occurrences as the positive-branch numeric audit.
No pair above 96963 accepts. That conclusion would not follow from
checking only the smaller positive-leading base range.

The two inputs cover every possible genuine six-edge center. A genuine
positive-leading center is in the first finite domain. A genuine
nonpositive-leading center has a supported form and hence its pair is
in the second finite domain. Applying every original carry and digit
equation to both domains proves both completeness and sufficiency of
the eight-row list.

## 3. Avoiding hidden losses during reconstruction

The numeric producer enumerates every allowed outgoing carry and tests
all digits for integrality and membership in `[0,b-1]`. The independent
validator reconstructs the original scalar columns, using the frozen
raw-column verifier rather than importing the new producer. Every
layer's complete ordered frontier, state count, and edge count are
checked. In each domain, edge counts equal state counts at every layer:
each retained state therefore has exactly one incoming history, by
induction from the initial state. Keeping one path per state cannot
discard an additional accepted word.

The complete integer witness retains the intended width, including
leading zeros. Direct fixed-width reversal verifies the defining
half-step identities. The validator also recomputes each accepted
word's canonical center form and its norm sign, and requires every
nonpositive accepted form to occur in the conic candidate list. The
739-pair enumeration is deliberately broader than the candidate forms:
this lets the digit check retain all legal histories at each pair.

For the cumulative catalogue, the shorter source-bound classifications
and all their accepted integer witnesses are replayed. Deduplication
uses `(base,width,value)`, so a change in hierarchy/suffix decomposition
does not manufacture a new fixed-width core.

## 4. Scope of the advance

The numerical 739-pair exploratory run was completed before assembling
the combined certificate. Its temporary output was discovery evidence;
the durable scripts reconstruct the domain from the source-bound conic
report and rerun every necessary raw-digit check. The positive-branch
package remains a separate prerequisite with its original limited
scope, so its eight observed acceptances are never mistaken for an
independent proof of the unbounded branch.

The new result extends a complete suffix classification by one edge.
It adds four binary fixed-width cores and the known base-52866 core to
the cumulative suffix catalogue. It does not establish a new ordinary
Lychrel family, an arbitrary-length suffix classification, or decimal
Lychrel existence.

```bash
python3 scripts/certify_dyadic_six_numeric.py
python3 scripts/validate_dyadic_six_numeric.py
python3 scripts/certify_suffix_six_conics.py
python3 scripts/validate_suffix_six_conics.py
python3 scripts/certify_dyadic_six_suffixes.py
python3 scripts/validate_dyadic_six_suffixes.py
```

The combined scripts require the independently validated conic package
as well as the positive-branch package. Their certificates bind the
exact prerequisite reports, proof documents, and implementation files.
