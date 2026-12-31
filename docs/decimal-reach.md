# How 75 sums rule out palindromes for 353 additions

**English** · [简体中文](decimal-reach.zh-CN.md) · [Topic index](topics.md)

**Result.** In the orbit of 196, none of the first **100,733,743** additions gives a palindrome. The same conclusion holds for [the family with a free middle](decimal-guard.md). The first 100,733,730 steps of that proof also fix the position of the first mismatch. For the last 13 steps here we allow that position to vary.

Starting from the actual integer at 100 million, [a separate replay](decimal-chain.md) extends the exclusion for 196 through step 120,461,599. Its assumptions on the middle differ from those of the earlier family.

## 1. A short certificate with its own family

Read a positive integer from both ends. Prescribe the first 75 sums of opposite digits in order, using `A` through `I` for 10 through 18.

```text
7EC8308CAD89CBCB75DH8796DA189AEB77896EBB96AEBD77H6CB76DB7A984HGHEDCDCA62541
```

**Every** integer of at least 150 digits with these sums avoids palindromes on its next 353 additions. Any number of middle digits may be inserted, including none. At width $150+r$ the number of inputs is

```math
10^r\min(q_0,19-q_0)\prod_{j=1}^{74}\min(q_j+1,19-q_j).
```

This counts all digit splits directly, excluding an initial zero. For example, the following 150-digit reference uses one specific choice of splits.

```text
176530085581846660597081581091955253695646195570806561673464497986848551230113115494768980436447516669708659055650635265908028517188515674808548003676
```

To connect the result to 196, split the second leg of the [long replay](../results/decimal_guard_100m.json) after 733,390 additions. At that point the cut has 75 fixed pairs and the shortened integer has 572,150 digits. Its two ends give exactly the displayed reference. Both the full orbit of 196 and the entire family agree there. Rejoining the two transcripts reproduces the original second leg byte for byte. The starting time for this local calculation is thus $100000000+733390=100733390$.

## 2. Letting the mismatch move

For 340 additions apply the [two-carry calculation](decimal-guard.md) with a tail limit of 65,536 to the short reference. At every step the common part contains a mismatch. At the end there are five fixed sums `66485` and 14,226 possible 12-sum continuations. The algorithm only removes duplicate prefixes or truncates all candidates equally. Thus every actual 17-sum prefix occurs in the set.

Now stop requiring a common position. For each candidate $q$ compute

```math
L=\sum_{j=0}^{16}q_j10^j,\qquad
R_b=b+\sum_{j=0}^{16}q_j10^{16-j},\qquad b\in\{0,1\}.
```

Take the 17 low digits of $L$ from the right, retaining zeros, and the 17 leading digits of $R_b$ from the left, including any new leading one. Compare and add them pairwise. Equality of all pairs is necessary for a hit. Keep the new sums for both carries and merge identical words. This includes every genuine path by induction.

| Additional step | Distinct input prefixes | Choices matching all pairs |
|---:|---:|---:|
| 1 | 14,226 | 0 |
| 5 | 92,793 | 0 |
| 10 | 161,026 | 0 |
| 13 | 591,266 | 0 |
| 14 | 1,139,656 | 135 |

Every one of the first thirteen rows has zero matches. The [full table](../results/decimal_reach.json) records all rows.

## 3. Exactly where this information stops

One of the original 14,226 prefixes is `6648576112AGD6099`. Insert a centre digit 2 and split the sums to obtain

```text
10000000001740000299069992116758465
```

Its first positive-time palindrome is reached after exactly **14** additions.

```text
9796509999999758179559718579999999056979
```

Thus 13 is sharp if we know only membership in the union of those 17-sum classes. Nothing shows that this witness, or a longer integer with the same behaviour, can follow the original 340 steps. In particular, the next step of 196 is not decided by this test.

**For all later times.** The first eight sums of every surviving prefix at step 353 suffice to reach a leaf of the [price tree](decimal-frequency.md). The largest price is 43. Put $V=100733743$. For 196 and every original free-middle input, the bound with endpoint prices gives

```math
254H(n,t)\le\max(0,23(t-V)+1011),\qquad 1011=23\cdot43+22.
```

## 4. Reproduction

The [C++ calculation](../scripts/decimal_reach.cpp) uses five-bit sums. The [independent auditor](../scripts/audit_decimal_guard.cpp) reconstructs the set of tails. The [Python verification](../scripts/decimal_reach.py) replays the reference with ordinary integers, checks the example and, with `--verify`, calculates both full place-value sums at every extension and looks up all final prices. These are computational checks. The general inequality has its own [verification boundary](decimal-frequency.md). The large trajectory is needed only to link the local input to 196.

```sh
xmake -b decimal_guard
xmake -b audit_decimal_guard
xmake -b decimal_orbit
xmake -b decimal_reach
xmake -b reduce_decimal_density
python3 -m unittest tests.test_decimal_reach
python3 -I -B scripts/decimal_reach.py --verify
```
