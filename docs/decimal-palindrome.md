# A sharp 28-pair test for decimal palindromes

**English** · [简体中文](decimal-palindrome.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A decimal integer can pass through a palindrome and later recover 27 digits at each end. Through 47 steps, one extra pair rules out every palindrome in between, including both endpoints. The result also holds when only **sums** return.

The [51-step classification](decimal-51.md) extends this exclusion through step 50 and finds the first exception at 51. Through 60 steps, 29 pairs suffice.

## 1. The test

Let $T$ be decimal reverse-and-add. Continue the iteration even at a palindrome. Write $q_j$ for the sum of the digits at distance $j$ from the left and right ends, starting at zero. Compare $d$ pairs of a positive $x$ of at least $d$ digits. The pairs can overlap.

```math
1\le p\le47,\qquad q_j(x)=q_j(T^p(x))\quad(0\le j<d).
```

* If $d\ge28$, each of $x,T(x),\ldots,T^p(x)$ has an **odd** pair sum within its first 28 pairs. None can be a palindrome.
* If $d=27$ and a palindrome occurs in that interval, necessarily $p=40$. The palindrome occurs at step 27 only. The [possible widths](decimal-spacing.md) are 63 and every integer from 65.

This differs from the [21,145-pair test](decimal-depth.md). That test identifies which times permit arbitrarily long matches. This one excludes palindrome visits during a **single** match. Neither test deals with times after step $p$.

## 2. All shortest exceptions

With actual digits matching at both ends, **768** inputs have the minimum length. The smallest is

`102592279571793202267237997620779799280072386219139718687318530`

With just the sums matching, **151,662,868,624,834,560,000,000** inputs have that length. The smallest is

`100410066400730200051010080620779799999794998419499889999599730`

All merge at the first addition. Here are the palindrome at step 27 and the result at step 40, in that order.

```
134986998899627974564657659948955679976559849956756465479726998899689431
102592279571793202267237997239396927036663082870383280072386219139718687318530
```

[Lean](../formal/DecimalException.lean) proves the two minima merge at step one and verifies the 27-digit match and the intervening palindrome for the first displayed input. [Both kernels](../results/decimal_exception_lean.json) checked these identities. The upper bound and minimality use a separate finite enumeration. A [variable-spacing construction](decimal-spacing.md) gives exponentially many examples at longer lengths.

## 3. Why an extra inward layer is necessary

Use the [decimal cut equations](decimal-depth.md). After the $d$ matched rows, we can ask for additional **open** rows. They need no equality between times zero and $p$. The digits read inward from either end continue through the full numeral, then give zeros. To check that this is legitimate, let a single input have $N$ digits and let $c_i$ be the carry into column $i$ from the right, with $c_0=0$. Write $e=c_N$ for the length gain.

At depth $j<N$ use low carry $c_j$. Without growth the high offset is $-c_{N-j}$. With growth it starts at zero, and just after reading pair $j$ it is $q_j-10c_{N-j}$, between $-1$ and $9$ because the sums are symmetric. At $j=N$ the input sum is zero. In the growth case the incoming low carry is one and the high offset equals the output units digit. This gives exactly the two remaining output digits read from opposite ends. Both offsets then vanish. In the no-growth case they already vanish. Every further row is zero. This also justifies using open rows for overlapping pairs.

## 4. Marking one time in the search

Use all 113,398,943 [admissible gain schedules](decimal-depth.md), including those with cycles. In each row of the graph of matched pairs, a phase can have an odd input sum, an even input sum, or an even input sum with identical incoming digits. The [two C++ enumerators](../scripts/decimal_palindrome.cpp) track two sets of phases from the outside in.

* All input sums seen at this phase have been even. Stop a branch when no such phase remains. No palindrome can occur there.
* All digit pairs entering the phase have been equal. At time zero we require **only even sums**. The original input need not be the word entering the same phase at time $p$.

One enumerator solves each row forward, the other backward. The [report](../results/decimal_palindrome.json) contains the individual marked rows at depths 27 and 28, with no lookahead required for either. Each record starts at its marked phase and lists the growth bits, the cut, the half-sums in decimal and the second flag. There are **186** records at depth 28. Over every rotation of time, none has even one additional open row. That proves the first assertion.

At depth 27 there are **181** records. Try every time origin. A palindrome marked at zero must have even sums on the new rows. At any positive time require equal output digits there, also testing time $p$ separately. After one through five additional rows, [Python](../scripts/decimal_palindrome.py) keeps 493, 16, 7, 3 and finally **two** possibilities. Both have the same $p=40$ and the same marked time 27. A second palindrome anywhere in the interval would also have appeared as a mark.

## 5. Completing the middle

The palindrome fixes both outside words at its phase. The cut equations then determine the ends at each subsequent phase, including the one that closes the match. Both surviving cases give the same two 27-digit words

`102592279571793202267237997` · `280072386219139718687318530`

For a sum match these words prescribe only the initial sums. If the input width were below 54, a nonempty suffix of the 27 sums would itself be symmetric, with an even middle term if its length were odd. No suffix passes this test. We may therefore take a middle of width $m\ge0$. For one step with outer offsets $a,c$ and growth $e$, the new middle must be a word of exactly $m+e$ digits, allowing leading zeros. Its value is

```math
W+\mathrm{rev}_m(W)+a\,10^m+c .
```

Only the pair sums of the initial middle matter. A center digit contributes twice. For each cut and each $0\le m\le10$, the [C++ search](../scripts/decimal_middle.cpp) tries one representative per choice, and Python separately evaluates the first sum by place-value coefficients. They impose the width at all times and a palindromic middle at step 27. One choice survives, at $m=9$. From the outside in it has pair sums $15,11,7,16$ and center digit 7. The 28th pair changes sum from 15 to 5.

For a sum $q$, the number of ordered pairs is $\min(q+1,19-q)$. Exclude the leading-zero choice at the first pair when available. The inner four factors give $4\cdot8\cdot8\cdot3=768$. With the first 27 sums free to split, multiply by 197,477,693,521,920,000,000. Taking the smallest allowed high digit at each free position gives the two minima above.

## 6. Reproduction

The first command rechecks the saved rows, open extensions, middles and counts. The second repeats the proof replay. The final command redoes the exhaustive native searches.

```sh
python3 -B -I scripts/decimal_palindrome.py
python3 -B -I scripts/decimal_palindrome.py --lean
xmake -b decimal_palindrome
xmake -b audit_decimal_palindrome
xmake -b decimal_middle
python3 -B -I scripts/decimal_palindrome.py --search --cache build/decimal-pal
```
