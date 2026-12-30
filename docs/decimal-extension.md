# When finite carry records give one infinite decimal orbit

**English** · [简体中文](decimal-extension.zh-CN.md) · [Topic index](topics.md)

**The missing condition is a uniform bound on the starting width.** There is a decimal Lychrel number with at most $b$ digits exactly when the finite tests below succeed for arbitrarily long durations with starting width at most $b$. The inputs, cut positions witnessing unequal digits and carry records may all change between tests. We do not know such a $b$.

For the [53-step growth pattern](decimal-projection.md) we can drop the unequal-digit condition altogether if we seek a Lychrel number somewhere on the orbit. This implication uses the [945-step exclusion](decimal-exclusion.md). A necessary condition on **any** successful record is that the low carries already have rank $21n$ after $n$ complete blocks. This rules out a fixed finite list of histories for all depths.

## 1. Recovering the whole integer from local equations

Let $x>0$ have width $w$. Number additions by their input time $t$, starting from zero. A row records $d=1$ for unchanged width or $d=10$ for a gain. The digit sums $q_j$ are read from opposite ends of the input at depth $j$, starting at zero, continuing across the center and set to zero beyond the full width. This padding is applied **after** reading the ordinary digits. At consecutive cuts $(a,c)$ and $(b,e)$ require the [usual equations](decimal-panel.md)

```math
q_j+10a=dh+b,\qquad q_j+c=l+10e,\qquad q'_j=h+l.
```

Offsets lie between $-1$ and $d-1$, carries are bits, $h,l$ are decimal digits and $q'_j$ is the sum at the same column on the next row. Start with cut $(0,0)$ and require the leading $h$ to be positive. A cut is aligned if it is $(0,0)$ or, on a gain, $(1,1)$. Mark each row at some unaligned cut at depth at most the current width, computed from $w$ and the preceding gains. A mark at row $t$ certifies that **output** $t+1$ is not palindromic. This is the [positive-step convention](positive-steps.md). The strict version also tests $x$.

For $T$ steps, specify the true initial sums through $w+T$ columns, including $T$ extra zeros. Impose the equations throughout this rectangle. Leave its last cut free. No later row needs a separate reflection or end test.

* At time $t<T$ the first $w_t+T-t$ input sums and cuts are forced, where $w_t$ is the actual width. A zero just beyond the word forces the high carry to vanish there. Working back determines the high carries. The low ones propagate directly from depth zero. The leading test forces the correct growth bit.
* On a flat step this determines the next sums except possibly the last one in that range. On growth the high digit can be read from the current cut and the now known high carry. No column is lost. This proves the assertion by induction. See [row recovery](../formal/ExtensionRow.lean) and the [finite equivalence](../formal/ExtensionCone.lean).

**Why limit the mark?** Take $x=1$ and $T=1$. With $q=(2,0)$, $d=1$ and successive cuts $(0,0),(0,0),(-1,0)$, both cells pass. The free last cut is unaligned even though the true output is 2. Conversely, omitting the guard zero entirely can let $x=18$ pretend to gain a digit. The two sums are $(9,9)$ and the false cuts are $(0,0),(-1,0),(-1,0)$. The actual output is 99.

## 2. The infinite quantifiers

With all columns present, every fixed cell lies in the forced part of some larger rectangle. [Lean proves uniqueness](../formal/ExtensionStrip.lean) of the entire array for each true padded start. Every row is marked exactly when every positive output avoids a palindrome.

If the initial width is at most $b$, there are at most $10^b-1$ positive inputs. A fixed input that fails has a finite first failure. If they all fail, their maximum first failure rules out every longer marked rectangle at once. This proves the bounded-width criterion. With unrestricted width, the [eleven-step family](end-recurrence.md) supplies arbitrarily long marked runs and deep returns. Yet no single integer can retain even 58 sums at every eleventh addition forever, by the [lifetime bound](decimal-lifetime.md). This illustrates the danger of interchanging the quantifiers for a prescribed pattern.

## 3. A finite test using only cuts

For the rest of this note the growth word starts at the following phase. A 1 means growth.

```text
10101001010100101000100010101001001110000111000110000
```

For $n>0$ set $T=53n$. Keep only the cut labels at depths 0 through $w+T$. In addition to their ranges, impose the following [finite tests](../formal/ExtensionBlock.lean).

1. The outer cut is $(0,0)$. At a gain the next cut has $a=-1$ or $c=1$. This is the leading-digit condition expressed in cuts.
2. On every column in each block, apply the [integer projection, parity-linked modulo-eight path and digit bounds](decimal-projection.md). Recover the entrance and exit sums. Require the first entrances to be the padded sums of $x$.
3. Every exit must equal the next entrance in that column, except at the last block. There is no wrap from the final row to the first. Test marks only if requested.

[The finite theorem](../formal/ExtensionBoard.lean) and [the infinite theorem](../formal/ExtensionExact.lean) give both directions. Only the growth pattern repeats. The cuts and block transitions may vary.

Assume the separately verified 945-step exclusion. From any successful unmarked test of $n+18$ blocks, discard nine blocks at each end. All $n$ remaining blocks are marked, and their starting integer at step 477 is itself nonpalindromic and has $w+189$ digits. Indeed every retained step has at least 472 earlier and later steps available. [Lean proves this deduction](../formal/DecimalExtension.lean) with the finite exclusion as an explicit hypothesis. For an infinite schedule the positive-step and strict conclusions already hold from steps 472 and 473 respectively.

## 4. A rank obstruction at the moving end

Let $c(t,j)$ be the low carry at cut $j$. At each gain, the cut at the old width has carry 1. Earlier this depth was either beyond the width or at the end of a flat step. In either case its carry was zero. Thus column $w+j$ first has a 1 at time

```math
\tau_j=53\lfloor j/21\rfloor+p_{j\bmod 21},\qquad 0\le j<21n ,
```

where the offsets $p_0,\ldots,p_{20}$ are

```text
0 2 4 7 9 11 14 16 20 24 26 28 31 34 35 36 41 42 43 47 48
```

The submatrix $c(\tau_i,w+j)$ is unit lower triangular. Consequently the $53n$ by $21n$ matrix of the new low histories has [full column rank over every field](../formal/ExtensionRank.lean). If column $w+j$ repeats with period $d>0$ from time $s$, then $\tau_j<s+d$. An infinite orbit cannot use a common transient and period at every depth. The [first appearance proof](../formal/ExtensionPivot.lean) concerns the moving edge, so it allows eventual stabilization at each fixed depth with increasing waiting times.

**Relation to ATG and SAC.** Take the bitwise XOR of any subset of these columns. Rank gives exactly $2^{21n}$ different words. The [Laurent label calculation](decimal-synthetic.md) distinguishes every pair in each of the two finite quotients. After relabelling by the binary coefficients, equality of two such words is the diagonal code, with ATG value $21n$ bits at unit distance. Under the unique divisibility assumption from SAC, every nonzero difference of these labels acts invertibly on the realized primitive factor. [Lean checks the encoding](../formal/ExtensionEncoding.lean) and records the external assumptions. These are binary labels extracted from one trajectory. Their sums need not be physical cut records, and the true high offsets need not be neutral. No count of distinct decimal orbits follows.

## 5. A real finite test and the remaining gap

Retain 180 digits at each end of [the 55,143-pair example](decimal-53-record.md) and advance this new 360-digit integer 47 times. The [378-digit start](../results/decimal_extension.json) gives a marked rectangle of 1,007 additions on 1,385 columns. The verifier checks all 26,315 block columns in two ways, by projection and by enumerating all 19 entrance sums. It also checks all 399 first appearances. The growth schedule holds for 26 more steps and fails at addition **1,034** from this start.

A different [110,298-digit start](decimal-seam53.md) shows why the depth of the test must grow too. Fix the true initial row and the prescribed 55,143 outer sums. Six more columns support a misaligned cut on every row forever. A seventh is impossible, and the actual orbit departs from the prescribed sums at step 32. This departure alone says nothing about a palindrome at that step.

[The double replay](../results/decimal_extension_lean.json) covers the general implications. [Python](../scripts/decimal_extension.py) checks the specific rectangle and its first departure. The rank bound rules out uniform periodic reuse of cut streams. A construction with changing streams and a bounded initial width, for arbitrarily many blocks, is still missing. Neither this test nor the 53-step return proves that 196 or another decimal integer is Lychrel.

```bash
python3 -I -B scripts/decimal_extension.py
python3 -I -B scripts/decimal_extension.py --lean
python3 -B -m unittest tests.test_decimal_extension
```
