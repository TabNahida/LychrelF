# Reversing packed digits in the Lean kernel

**English** · [简体中文](packed-digits.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** The [four-step census](four-survey.md) includes seeds hundreds of thousands of digits long. [PackedDigits.lean](../formal/PackedDigits.lean) proves a method for evaluating a digit string and its reversal in logarithmically many rounds of operations on whole integers. The integers are large, so this counts rounds, not bit operations.

## 1. Detect every invalid digit

Let $1<b\le B=2^u$ and $N=2^d$. Pack one base-$b$ digit into each of $N$ slots of $u$ bits, padding on the high side with zeros. We have to check that even an untrusted integer $x$ encodes legal digits. Write

```math
M=1+B+\cdots+B^{N-1},\qquad t=(b-1)M,\qquad y=t-x.
```

Require $x\le t$. Compute the bitwise XOR of $x,y,t$, then mask by $M$ using bitwise AND. The result must vanish. At bit $ui$ of $x+y=t$, the XOR of the three bits equals the carry into that bit. The mask examines exactly the slot boundaries. There is no carry out of the final slot because $t<B^N$. Thus the two digits in each slot add to $b-1$, proving legality. Conversely any legal digit admits its ordinary complement, so this test loses no valid input.

## 2. Merge adjacent slots

In a round with $N\ge2$, put a string of $u$ one-bits into every even-numbered slot, counting from zero on the right. After applying this mask to $x$ to get $L$, put $H=(x-L)/B$. In each double slot, $L,H$ now give the two adjacent values at a common offset. Compute

```math
L+bH\quad\text{or}\quad H+bL.
```

Use the first expression in every round to evaluate the word and the second in every round to reverse it. Each value fits inside a double slot because $B\ge b$. Replace $(B,b,N)$ by $(B^2,b^2,N/2)$ and repeat. With one slot left the result is a single natural number. For an original width $w\le N$, dividing the reversed value by $b^{N-w}$ removes the padding. Bounds on the forward value enforce the claimed width.

For example, take $b=10$, $u=4$, $N=4$. The padded word `0172` gives pairs with forward values 72 and 1, hence 172. Their reversed values are 27 and 10, giving 2710. Dividing by ten returns 271. A hexadecimal slot A in the input would fail the carry test.

## 3. What the checkers trust

`PackedDigits.convert_correct` proves the reversed output agrees with `RunCertificate.splitReverse` applied to the forward value. [PackedRuns.checked](../formal/PackedRuns.lean) then derives the original strict Lychrel predicate. For scale, [SlotLiteral](../formal/SlotLiteral.lean) emits a balanced tree of additions and left shifts with literal leaves of at most 4,096 bits. Neither elaborator occurs in the exported proof.

The [independent reader](../scripts/packed_proofs.py) checks the predicate, base and explicit integer in every exported statement. It compares the integer with a separate evaluation of the original digit list, restricts the axiom set and replays each file with two kernels. Replacing a proof by a sort in the first export must fail in both. The [report](../results/four_survey_lean.json) binds the proof sources, data index and exports by hash.
