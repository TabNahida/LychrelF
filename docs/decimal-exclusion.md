# A 945-step decimal growth record rules out a palindrome at its center

**English** · [简体中文](decimal-exclusion.zh-CN.md) · [Topic index](topics.md)

Take any positive decimal integer and keep adding its digit reversal, continuing even after a palindrome. Write a 1 for an addition that increases the number of digits and a 0 otherwise. Read the following word cyclically, from any phase.

```text
10101001010100101000100010101001001110000111000110000
```

**If 945 consecutive additions match this word, the result of the 473rd addition in that interval cannot be a palindrome.** The hypothesis concerns lengths alone. No digits, inner carries, lower bound on the initial width or periodic return of the ends are prescribed. The conclusion uses finite exhaustive computation.

The word comes from the [53-step return](decimal-53-record.md). Keep the first and last 180 digits of [that example](../results/decimal_55143.txt), deleting everything between them. This 360-digit integer starts at phase 6 and matches 1,080 additions. The rule covers outputs 473 through 608, including all 53 phases. Addition 1,081 breaks the pattern.

## 1. What this would prove for an infinite orbit

Let $x_0>0$, let $x_{t+1}$ be the next integer, and number the additions by their input time $t$. Suppose the record follows a fixed rotation forever from addition $a$ on. Apply the rule with the mark at each $m\ge a+472$. All outputs $x_{m+1}$ avoid palindromes. Thus

- $x_{a+472}$ is a Lychrel number under the [positive-step convention](positive-steps.md).
- $x_{a+473}$ is a Lychrel number even when the initial term is tested.

Earlier visits do not affect these statements. To conclude the same for $x_0$ under the first convention one would also check outputs 1 through $a+472$. **We have no proof that any finite integer follows this cycle forever. The decimal existence problem and 196 remain open.**

## 2. A column test with a marked output

Measure time relative to the marked addition, which is now at 0. The phase $p$ is the index of its growth bit, starting at zero. Let $d$ equal 10 on a gain and 1 otherwise. At one mirror pair of positions take the sum $q$ of input digits. The output has high and low digits $h,l$ and next sum $r$. The outer gate is $(a,c)$ and the next inner gate is $(b,e)$.

```math
q+10a=dh+b,\qquad q+c=l+10e,\qquad r=h+l .
```

Use $0\le q,r\le18$, decimal digits $h,l$, offsets $-1\le a,b<d$ and bits $c,e$. At the outside start with $(0,0)$ and require $q,h>0$ there. On the marked row alone require $h=l$ in every column. [Zero extension](decimal-padding.md) makes these tests necessary even when columns overlap or pass the actual width. Reversal still uses the ordinary width.

Begin with one vertex at each time and the outside gate on every arc to the next time. A vertex after $j$ columns names the entire vector of $j$ sums at that time. To add a column, extend each old arc by all allowed moves. A forward pass and a backward pass restrict each sum to those supported from both time boundaries. Keep every such transition. Only then may we shorten the time interval, retaining the marked addition. Dropping conditions can let extra paths through. An empty layer still rules out every actual orbit that would meet the hypothesis.

## 3. Why use more than one pass through the columns?

On a marked step with no gain, the equations force all gates on that row to be zero and $q=h=l$ at each column. Thus the surviving vectors on this row are ordinary strings of digits. Any real palindrome must have one of the surviving prefixes.

Project the surviving vectors to the first $k$ columns. Restart from the outside, imposing this necessary prefix set at the marked row. A new pass may keep more past steps and fewer future steps, or the reverse. Different passes test the same hypothetical integer. A resource limit cannot certify an exclusion.

| Phase | Earlier and later additions on each side | Rounds | First empty column in the last round |
|---:|---:|---:|---:|
| 10 | 391 | 1 | 34 |
| 13 | 320 | 1 | 32 |
| 17 | 472 | 8 | 60 |
| 23 | 472 | 6 | 56 |
| 27 | 380 | 3 | 51 |

Of the 48 other phases, 31 fail at the outermost pair. At phase 17 the seven successive prefix lengths are 35, 43, 46, 49, 53, 54, 54. The second length-54 set has 4,248 words, down from 4,957. Column numbers here start at one. The table gives sufficient margins for this calculation. Their optimality is open.

## 4. How much can one wrong bit change?

Fix any alignment of the cycle. Write $D(N)$ for the number of mismatches in the first $N$ growth bits, and $V(n)$ for the number of palindrome visits among the $n$ outputs starting with $x_{473}$. Then

```math
V(n)\le 110\,D(n+944).
```

Let $L_p,R_p$ be the actual left and right margins for each phase in the [plan](../results/decimal_exclusion_plan.json). Every visit counted in $V(n)$ needs a mismatch in its own interval. A mismatch at phase $d$ can affect a center at relative offset $h$ only if

```math
p=(d+h)\bmod 53,\qquad -R_p\le h\le L_p .
```

The maximum count of such offsets is 110, attained at phases 9 and 11. This counts affected tests, without asserting that all can produce palindromes together. Summing the counts gives the bound. In particular, mismatches of density zero imply palindrome visits of density zero. Infinitely many sparse visits remain possible under this estimate.

## 5. What was checked

The [CPU](../scripts/decimal_exclusion.cpp) guesses the inward carry. The [CUDA](../scripts/cuda_exclusion.cu) program tries all high output digits. They reconstruct the graphs independently from the interval table and agree on each layer count, on the prefix summaries and on all exclusions. [Python](../scripts/decimal_exclusion.py) also solves the digit equations by trying the new high offset, replays the 48 smaller phases with base-19 vertex names, and checks the [summary](../results/decimal_exclusion.json). A full GPU replay needs about 21 GB of free device memory.

[Lean](../formal/MarkFeedback.lean) proves that the local tests, both reachability passes, shortening and prefix reuse keep every real solution. It also proves the [tail implication](../formal/MarkTail.lean) and [the count 110](../formal/MarkTable.lean). The 53 finite exclusions form the explicit hypothesis `DecimalMark.Table`. They are computed outside Lean. The [two-kernel replay](../results/decimal_exclusion_lean.json) checks the logical steps. The [ATG and SAC II results](decimal-synthetic.md) describe other aspects of carry compatibility. Here exclusion needs the full digit constraints.

```bash
xmake build decimal_exclusion
python3 scripts/decimal_exclusion.py --native
python3 scripts/decimal_exclusion.py --small
python3 scripts/decimal_exclusion.py --lean
xmake build cuda_exclusion
python3 scripts/decimal_exclusion.py --cuda
```
