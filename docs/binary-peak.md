# How large can both binary parent sets be?

**English** · [简体中文](binary-peak.zh-CN.md) · [Topic index](topics.md)

Let $A$ and $B$ count the $D$-bit and $(D-1)$-bit positive integers sent to the same $D$-bit target $y$ by one binary reverse-and-add step. For every $D\ge17$ put $k=\lfloor(D-11)/2\rfloor$. Then

```math
AB\le 2^{2k+1},\qquad \min(A,B)\le 2^k.
```

Both bounds hold without any hypothesis about palindromes. A single **strict Lychrel** target attains both at every such width, with $(A,B)=(2^k,2^{k+1})$. **Every parent** of this target is strict as well. For example, the two counts at 1,000 bits are $2^{494}$ and $2^{495}$. See the [smaller widths](binary-overlap.md) for the full existence classification.

## 1. Why a product counts pairs

Write down the sums of opposite digits of a parent, outside in. At fixed width the target uniquely determines this list and the optional middle digit by [paired carry recovery](paired-preimages.md). For an interior sum 1 either split is possible, while 0 or 2 forces the bits. The leading pair has no choice since the first bit is 1. Thus each count is zero or a power of two. The product counts ordered pairs of parents, one of each width.

Let $I,J$ be the two inner sums of a number and its reversal, padded to the remaining input widths $n+1,n$. Keep the equation

```math
I+w2^n+z=J,\qquad -3\le w\le 1,\qquad -1\le z\le1.
```

The initial state is $(0,0)$. Peeling opposite sums $q,r$ from the two inputs reduces $n$ by two and sends

```math
w'=2(q+w)-r,\qquad 2z'=q+z-r.
```

This follows by substituting $I=2I'+q(2^n+1)$ and $J=2J'+r(2^{n-1}+1)$. The second equation requires even parity and keeps $z'$ in range. The remaining sums lie between zero and twice the all-ones words, forcing the stated bounds on $w'$. At the very first pair $q,r\ge1$, so only $q=r=1$ survives, entering $(1,0)$. The long input then starts in 1 and the short input cannot produce more than $D$ bits, so the output width is exact.

At $n=0$ try a single long digit $m$ with $2m+w+z=0$. At $n=1$ try one last long pair and one short digit with $3q+2w+z=2m$. Reading the equations backwards gives a valid pair of profiles for every successful path. Uniqueness at either width prevents double counting targets.

Charge a loss of one per forced pair on either side. There are $D-1$ pairs in total. Including the two leading losses, the minimum loss is 9 at odd widths and 10 at even widths in our range. In [BinaryCost.lean](../formal/BinaryCost.lean) the 15-state lower bounds after the leading pair are tabulated up to $n=15$, then repeated by parity from $n=14$. The kernel checks every local inequality and both center rules. This bounds $AB$, and the minimum follows because both factors are powers of two when positive.

## 2. Reaching the bounds without a palindrome

Write $D=11+2k+e$ with $e\in\lbrace 0,1\rbrace$. In strings, exponents repeat bits. For all cases except 18 bits take

```math
y=10100\,1^{k+e}\,01\,0^k\,1001.
```

The long pair sums are $`10012\,1^{k-1}\,0`$ with an extra final 2 when $e=1$. The short sums are $`1212\,1^k\,0`$. The odd-width input has middle digit 1. Both lists give $y$ by addition. After the leading pair they contain $k$ and $k+1$ free pairs. The outer sum 1 rules out a palindrome for every parent.

For $k\ge4$ the target enters a four-step growing family after five additions for odd $D$ and nine for even $D$. The [phase list](../results/binary_peak.json) gives the words at $k=4$ starting at time $t=0$. For general $k$ insert $k-4$ bits at each end just inside the first and last eight bits, using nine bits instead when $t\ge9$. The high inserted bit is 1 at even times and 0 at odd times. The low bit is its complement. After entrance, for every completed group of four steps also insert one bit just inside each two-bit end, with high bit $t\bmod 2$ and complementary low bit. [BinaryStrands.lean](../formal/BinaryStrands.lean) proves all transition identities with both parameters free. The first and last three bits before entrance, and two bits thereafter, already differ under reversal.

At 17 bits the word `10100111010001001` reaches [$A(9)$](radix-shift.md) in thirteen additions. At 18 bits use `101010000110001001`. Its lists are `100121120` and `12121112` with short middle digit 0. It reaches `110100010010010000101` after four additions and enters a separate four-step family. Both finite routes and all subsequent steps are certified in [BinaryPeak.lean](../formal/BinaryPeak.lean).

## 3. Counting ties and all undominated choices

The following enumeration includes **all** targets with both widths, including palindromes. It uses a finite recurrence checked by [Python](../scripts/binary_peak.py). The Lean result concerns the sharp bounds and strict witnesses above.

Exactly **two** targets maximize $AB$ at each odd $D\ge17$, and **four** at each even $D\ge20$. All have the same two counts as our strict witness. At 18 bits the five possible optimal pairs of exponents $(3,4),(4,3),(5,2),(6,1),(7,0)$ occur $4,3,7,1,1$ times, respectively. Among these sixteen targets, seven maximize the minimum as well.

A choice is undominated when no other target can improve either count without reducing the other. The complete lists for large widths are below. Each row gives $\log_2 A$, $\log_2 B$ and the number of targets.

```math
\begin{array}{c|ccc}
D & \log_2 A & \log_2 B & N\\ \hline
2k+11\ge17 & k & k+1 & 2\\
 & k+2 & 1 & 3\\ \hline
2k+12\ge22 & k & k+1 & 4\\
 & k+1 & 3 & D-15\\
 & k+2 & 2 & D-11\\
 & k+3 & 1 & 1\\
 & k+4 & 0 & 1
\end{array}
```

Here is a reproducible finite induction. Start at the centers and add a pair to each input using the transitions in reverse. The leading pair stays separate. Keep three vectors indexed by the 15 states.

1. Keep all splits of minimum total loss and their multiplicities, discarding totals above 8. This is exact up to 8 because losses never decrease. The full vector agrees at widths 21 and 23 and at widths 22 and 24. The earlier cases follow by direct recurrence.

2. Minimize the short loss alone, clipping at 3. Equality of vectors at widths 19 and 21 and at widths 24 and 26 gives a permanent bound. At the entry state the loss is at least 3 from odd width 17 and even width 22. Thus $B\le2^{k+1}$. Only choices with $A>2^k$ could add another row.

3. For odd widths keep counts by long loss up to 3 and by free short pairs capped at 3. For even widths use 4 for both cutoffs. This covers exactly the remaining range of long losses. The recurrence is linear on the full count vector. Its second difference vanishes at odd widths 21, 23, 25 and its third difference vanishes at even widths 22, 24, 26, 28. Applying the same linear map preserves zero differences. At the entry state the displayed boundary counts are constant or linear and the cells above them are zero. This proves the table for all future widths.

```sh
python3 scripts/binary_peak.py --lean
python3 -m unittest tests.test_binary_peak
```
