# Which short periods survive 41 decimal additions?

**English** · [简体中文](decimal-short-period.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Start at `100000019084039` and write 1 whenever the next addition gains a digit, 0 otherwise. The first 40 bits are eight copies of `10001`. The 41st bit is 0. No positive decimal start, however wide, keeps a record of least period 5 for longer.

**Theorem.** In any run of at least 41 additions, a least growth period at most 10 must be **2, 4, 7 or 9**. The threshold 41 is sharp. The same list is necessary for a least eventual period at most 10 of any of four records, namely growth, leading digit, units digit or the sum of the two ends.

## 1. Six exact maxima

Add the decimal reversal without leading zeroes and continue through every palindrome. A length $n$ record has period $p>0$ if letters $i$ and $i+p$ agree whenever both are present. The final copy may be incomplete. We take the smallest such $p$. Each example starts at the first bit shown.

| Least period | Maximum length | First block | A start attaining it |
|---:|---:|:---|---:|
| 1 | 4 | `0` | 10 |
| 3 | 13 | `001` | 1002 |
| 5 | 40 | `10001` | 100000019084039 |
| 6 | 19 | `000101` | 160079690 |
| 8 | 19 | `00110001` | 1004591 |
| 10 | 38 | `0010101001` | 105034903 |

The word `010101` has period 6 but least period 2. Counting such records under 6 would invalidate the bound. These finite bounds apply to growth only. The [width decoders](decimal-gauge.md) transfer the **eventual** periods exactly, with a possible shift of the onset.

## 2. Why a finite calculation covers every width

If a run lasts for two blocks or more, its least period is $p$ exactly when it repeats a block of length $p$ fixed by no nonzero rotation shorter than $p$. Indeed a shorter period makes the first block equal to its rotation, and such an equality gives a shorter period throughout the repetition. Try all binary blocks at each of the six lengths, keeping all distinct starting phases. To disprove a longer run it suffices to test one step past the proposed maximum.

The [208 possible ten-bit records](decimal-outlook.md) already forbid five equal bits and most longer candidates. For the five other lengths, 3, 10, 6, 24 and 30 starting blocks pass this first filter respectively. Every remaining candidate contains one of [eleven forbidden factors](../results/decimal_short_period.json). Here is how the proof eliminates each factor.

1. Its first nine bits force the outer digit sum. Add further opposite sums one by one, branching over 0 through 18. Reading beyond the centre is allowed. Beyond the full width both digit streams are zero. Allowing all sums can only enlarge the set of possibilities.
2. For each prefix, try both high carries from the unseen part. Ordinary decimal addition gives the next growth bit and the next prefix of the same length. Drop a branch on a mismatch. A previously proved exclusion for a shorter prefix can also close a branch.
3. Suppose the addition grows, the last sum read is 9 and the two carries at the cut disagree. Then **the next high carry at the same cut equals the current low carry**. Choosing the other value forces another sum 9 one column deeper with the same disagreement. Iterating contradicts the zero padding. The two directions are [noReturn](../formal/DecimalDelay.lean) and [mustReturn](../formal/ShortCarry.lean). The constraint is forgotten if the prefix is shortened.

The eleven trees have 1,307 leaves. Their proofs share subproblems, using 5,792 nodes in total and at most five sums at once. Nine nodes require a specific high carry. The [Lean verifier](../formal/ShortCover.lean) checks the entire branching cover and [every successor](../formal/ShortBranch.lean).

## 3. What follows for infinite orbits

If a tail repeats with least period $p\le10$, the first 41 growth bits of that tail have least period $p$ too. Any shorter period there already matches one full turn and extends by repetition, contradicting minimality. Thus the six exclusions apply. The argument neither constructs an infinite periodic orbit nor rules out aperiodic behaviour. A short period in time is compatible with [large spatial periods](decimal-spatial.md) within the individual numbers.

[Main theorems](../formal/DecimalShortPeriod.lean) · [six bounds](../formal/ShortBound.lean) · [kernel replay](../results/decimal_short_period_lean.json) · [independent checks](../scripts/decimal_short_period.py)

```sh
xmake -b decimal_pulse
python3 scripts/decimal_short_period.py
python3 scripts/decimal_short_period.py --lean
```

The last command requires the [Lean verification tools](../scripts/proof_replay.py). Both kernels replay the declarations and reject a deliberately corrupted proof.
