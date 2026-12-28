# Palindrome visits when decimal width gains alternate

**English** · [简体中文](decimal-alternation.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Watch the width after each decimal reverse-and-add step. If growth and no growth alternate for at least nine steps, **at most three** of the outputs can be palindromes, and all must occur within the **last seven** steps. The starting integer need not be a palindrome and the ends need never repeat.

## 1. Reading the last few steps

Start from any positive integer and continue the iteration at palindromes. Take $p\ge9$ consecutive additions with alternating growth bits, starting with either bit. A 1 means that the width increases by one. Count visits from step 1. Measure the distance of a visit from the final step, so that a visit at step $p$ has distance zero.

* If the last step does **not** increase the width, the distances must form a subset of $\lbrace0,2,6\rbrace$ or a subset of $\lbrace0,4\rbrace$.

* If the last step **increases** the width, the distances must form a subset of $\lbrace1,5\rbrace$ or a subset of $\lbrace3\rbrace$.

All 15 possibilities, counting the last bit, occur at nine steps. These are necessary conditions for every greater length. They say nothing about visits after the observed interval.

The example `157` attains both bounds. Its growth bits are `010101010`, with palindromes at steps 3, 7 and 9.

```text
157 → 908 → 1717 → 8888 → 17776
    → 85547 → 160105 → 661166 → 1322332 → 3654563
```

Nine is also the first horizon for which the seven-step margin holds uniformly. With eight alternating additions from `1003137` the first output, `8316138`, is already a palindrome. An infinite alternating tail, if one exists, can have no palindrome after its starting point. We have no proof that any positive decimal orbit has such a tail.

## 2. The complete list through nine steps

Record a hit at step $t$ by adding $2^{p-t}$ to a mask $m$, initially zero. In the example above $m=64+4+1=69$. A pattern specifies $p$, the last growth bit and $m$. The [table](../results/decimal_alternation.json) gives all 114 patterns. For each one it lists the smallest input, all impossible widths and the number of inputs at the smallest width.

The last column gives the first width from which **all** patterns at that spacing can be realized at **every** width.

| Steps | Patterns | Maximum visits | All widths from |
|---:|---:|---:|---:|
| 1 | 4 | 1 | 3 |
| 2 | 6 | 2 | 6 |
| 3 | 8 | 2 | 6 |
| 4 | 11 | 2 | 10 |
| 5 | 15 | 3 | 19 |
| 6 | 18 | 3 | 19 |
| 7 | 21 | 4 | 19 |
| 8 | 16 | 3 | 9 |
| 9 | 15 | 3 | 9 |

For example, a nine-step return to palindromes at exactly 3, 7 and 9 is possible at three, six and seven digits and every width from nine. At three digits there are eight choices, the smallest being `157`. The six-step pattern ending in growth with hits exactly at 1 and 6 has smallest input `10000497207`. Its possible widths are 11, 15, 17 and every width from 19.

## 3. Proof of the time restrictions

Use the [three-sum equations](decimal-phase.md) and the [palindrome landing test](pal-landings.md). Write the first three opposite digit sums as $a,b,c$ and the carry from the third pair into the high digit of the second as $h$. Track $a,b$ exactly and allow either value of $h$. The [Lean proof](../formal/DecimalAlternationRules.lean) adds four implications to the ordinary transition.

1. A growing palindrome has digits at most two. Its double must be a palindrome.

2. From $a=16$, $b=9$, $h=0$, the third sum at the next step is at least nine.

3. When the third sum is at least nine, a palindrome without growth forces that sum to be nine and to become 18.

4. From $(14,12,18)$, the third sum becomes 12. A palindrome without growth is then impossible at the following step.

Each implication lasts only as long as needed. For every possible transition, try a miss and, when the necessary conditions allow it, a hit. [The finite check](../formal/DecimalAlternationChecks.lean) verifies that every prefix through step nine belongs to the listed set. [Concrete inputs](../formal/DecimalAlternation.lean) attain every entry, so the list is exact.

The first result of any nine-step window cannot be a palindrome. Discard that step and apply the argument again. The last nine steps have all remaining hits. [Lean proves this for arbitrary length](../formal/DecimalAlternationHistory.lean). Both kernels check the [export](../results/decimal_alternation_lean.json) and reject a modified proof.

## 4. Counting starts and determining widths

This part uses computation. Every start is counted regardless of whether it is already palindromic. In the [C++ census](../scripts/decimal_alternation.cpp), enumerate the first 13 widths by pair sums and any central digit. All splits of a pair sum give the same first result. A sum $q$ contributes $\min(9,q)-\max(e,q-9)+1$ choices, where $e$ is one at the outermost pair and zero elsewhere. The [census](../results/decimal_alternation.txt) covers 517,504,689 sum and center assignments and all 9,999,999,999,999 positive starts at those widths.

For a witness $x$ of width $d$ and a total of $r$ gains, every width $n\ge2d+r$ works by using $x(10^{n-d}+1)$. At each observed time the copies are disjoint. Fixed-width reversal and addition preserve the two copies. The gains are unchanged, and the whole numeral is palindromic exactly when one copy is. This is the [two-copy construction](verified/appendix-lift/README.md).

Between 13 digits and that bound, the [checker](../scripts/decimal_alternation.py) supplies direct witnesses except for six patterns requiring a closer look. Each of these ends with a growing palindrome at step 5 or 6, possibly followed by its compulsory double. Use the growth words `10101` and `010101`. Keep only states where the final addition still satisfies the growing palindrome condition.

Peel a pair from each time slice. Retain the [carry cut](decimal-exterior.md) and the mask of steps whose palindrome test has not failed. The test checks a sum less than ten without growth, and zero or eleven with growth. At every depth try an empty center and all ten single digits. Propagate the center with the offsets in the cut, testing its own sums as well. This counts all paths, since the input loses two digits per layer. Through 12 layers there are at most 406 states at any one depth. The results agree with the independent census at all common widths.

## 5. Reproduction

The example command prints a 100-digit start with the same nine-step record as `157`. The last two commands repeat the full split census.

```sh
python3 -B -I scripts/decimal_alternation.py
python3 -B -I scripts/decimal_alternation.py --example 9 0 69 100
python3 -B -I scripts/decimal_alternation.py --lean
xmake -b decimal_alternation
python3 -B -I scripts/decimal_alternation.py --native
```
