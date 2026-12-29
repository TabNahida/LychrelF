# Sixty-eight low carries determine the growth phase

**English** · [简体中文](decimal-timing.zh-CN.md) · [Topic index](topics.md)

**For ordinary decimal integers, 68 is the exact worst case.** Assume the growth bits follow a rotation of the following cycle, where 1 means growth. At a fixed [neutral cut](decimal-lock.md) observe just one bit per addition, the carry entering from the low end. The sum at the first pair inside the cut must still differ from nine on the last observed row. Under these hypotheses the first 68 bits determine the starting phase. No width restriction is needed.

```text
10101001010100101000100010101001001110000111000110000
```

Phase zero starts at the first bit shown. The growth bits are hidden from the observer. Once the phase is known, [seventeen readings](decimal-seventeen.md) recover the initial sum. Sliding that test along 68 readings recovers the first **52 sums**. The proof does not assume that 196, or any other specific seed, has this growth pattern forever.

## 1. Two ordinary integers

Use depth 54 in both 130-digit inputs. Their phases are 10 and 27 in the order shown. The two rows after the inputs give their 68 carries. Only the final bit differs.

```text
1620747978999658995999999999999999999999999999999999996290399900000034100400000000000000000000000000000000000370960009996879758025
1512168778274949998907995999999999999999999999999999996492299390000109200400000000000000000000000000000350770060999949472878852215

10110101010100010110010110100101010010101001010101011010101101010101
10110101010100010110010110100101010010101001010101011010101101010100
```

[Lean](../formal/TimingReal.lean) checks each integer by ordinary reverse-and-add, its width, the two growth phases, every neutral gate and avoidance of nine. [The numerical check](../scripts/decimal_timing.py) evaluates the cuts directly from integer prefixes and suffixes. No choice of inner carry is supplied in these examples.

To construct the pair, take the first and last 500 digits of the [long reference](../results/decimal_55143.txt) as a single 1,000-digit number. Apply $47+i$ additions for phase $i$, then retain the outer $d$ digits at each end. The following parameters describe the missing middle by opposite digit sums.

| Phase | $d$ | $R$ | $L$ | Vector $v$ |
|---:|---:|---:|---:|---|
| 10 | 10 | 3 | 33 | 6, 2, 13, 0, 3, 10, 13, 12 |
| 27 | 16 | 2 | 27 | 6, 4, 13, 2, 2, 11, 18, 3, 10 |

From the outside in, use $R$ copies of 18, the reversal of $18-v$ taken componentwise, then $L$ nines, $v$, and $R$ zeros. Split a sum $s$ into high digit $\min(9,s)$ and low digit $s-\min(9,s)$. The measured cut is just after the run of nines. This recipe is only for finding the two inputs.

## 2. The exact cost in a strip

Allow arbitrary initial vectors of $k$ opposite sums and leave the inner boundary free. Require the first sum to avoid nine. A record with $n$ readings needs $n-1$ transitions. On the final row the side of nine fixes the last reading. It admits a local outgoing step with no further restriction on the next row. This convention is enough for the upper bound on real inputs.

| Columns | Least sufficient readings | Example phases at the previous length |
|---|---:|---|
| 1–3 | No finite length | 0, 25 (periodic) |
| 4 | 81 | 15, 35 |
| 5 | 74 | 20, 37 |
| 6–7 | 73 | 21, 38 |
| 8–16 | 69 | 21, 38 |
| 17+ | 68 | 10, 27 (integers) |

Additional columns only restrict a path. [The finite witnesses](../formal/TimingSamples.lean) at widths 4, 5, 7 and 16 therefore give all the intermediate lower bounds. The two integers in Section 1 project to every width by the [end-of-input rule](decimal-padding.md). They attain the lower bound of 67 shared readings even with the total width and cut depth known.

## 3. Certifying the upper bounds

Consider every pair of different phases. Interchange the two strips to make the offset between 1 and 26 modulo 53. Complement every digit on both sides if necessary to start the low bit at one. At each step propagate **sets of entire possible vectors**, splitting according to whether the bit changes. A bit of one requires the first sum to be below nine. For zero it must be above nine. After a flip replace each sum $q$ by $18-q$ to return to the original orientation. A branch survives only if both sets are nonempty.

In four columns none of the $53\cdot26$ phase pairs survives 81 readings. For the sharper bounds, start from every remaining triple of two phases and a common word at each stated length. Here are counts up to simultaneous complementation and exchange.

| Readings | Triples | Excluded at 5 | At 6 | At 7 | At 8 | At 17 |
|---:|---:|---:|---:|---:|---:|---:|
| 68 | 214 | 159 | 36 | 5 | 10 | 4 |
| 69 | 169 | 132 | 26 | 3 | 8 | 0 |
| 73 | 45 | 42 | 3 | 0 | 0 | 0 |
| 74 | 30 | 30 | 0 | 0 | 0 | 0 |

The [certificate](../results/decimal_timing.txt) contains one `stop` line per triple, giving the failed side (0 for the first phase), column count and nested intervals of row indices, endpoints included. Start from all allowed first-column transitions. At each lift [test both ends for reachability](decimal-laps.md) before forgetting any outer time layers. The final lift must be empty. The windows can add spurious possibilities but cannot lose a real trajectory. If no interval fits the memory budget on one side, only a contradiction on the other side can complete that line.

## 4. Infinite records and periods

In three columns, start the first strip at phase zero and try all 26 offsets. At 107 readings only offset 25 survives. The six words beginning with one all have the same first 53 change bits (one for a change), namely

```text
11111111011111101110111111111111101111110111111110111
```

Apply this at every block boundary on a two-sided path. The 47 changes reverse the orientation after 53 additions. The least period is 106 because 53 is prime and the changes are nonconstant. Two closed paths starting with $(0,9,5)$ and $(7,17,15)$ realize the same word. Thus the only two-sided low records with more than one phase at width three are the 106 shifts of this cycle. At most two phases can meet, since twice 25 is neither 25 nor its negative modulo 53.

**Two columns force every eventual low period to be divisible by 53.** If a period were coprime to 53, its multiples would visit every growth phase. Each gain flips the carry at an active pair. Periodicity would therefore force a flip at every step of the tail. From phase zero only 23 alternating readings are possible. One column alone allows perpetual alternation. In the orientation below nine, the flip on a gain sends $q$ to $8-q$. On a flat the options $17-2q-\delta$ that lie in $0,\ldots,8$ cover this entire set. Backward construction gives arbitrarily long paths, hence an infinite one by finite branching.

For seven or more columns the least eventual low period is $53p$ exactly when the least eventual [flat high-bit period](decimal-alignment.md) is $32p$. Indeed both periods must be whole blocks. The [circle coding](decimal-coding.md) determines the high tail from the infinite low tail and the [seven-column comparison](decimal-collision.md) gives the converse at fixed phase. Apply the two implications to a tail and its shift by any number of blocks. For an actual permanent neutral cut the [exterior](decimal-lock.md) guarantees eventual periodicity. This is conditional on continued neutrality, the repeated growth word and the first sum avoiding nine.

## 5. Verification

[C++](../scripts/decimal_timing.cpp) uses explicit base-19 vectors, and [Python](../scripts/decimal_timing.py) rebuilds the candidate sets with tries, then checks every exclusion using its own decimal transitions. The [report](../results/decimal_timing.json) includes witnesses, counts and a digest. [The two Lean replay checks](../results/decimal_timing_lean.json) cover the lower-bound examples. The exhaustive upper bounds are computational.

```bash
xmake -b decimal_timing
python3 -I -B scripts/decimal_timing.py --native --lean
python3 -B -m unittest tests.test_decimal_timing
```
