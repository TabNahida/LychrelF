# When do long end matches repeat?

**English** · [简体中文](end-recurrence.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A single test for long end matches also decides whether one input can pass the test many times. In decimal, for example, there are numbers whose two ends reappear every **11** additions for as many rounds as we prescribe. We can prescribe how many digits must agree, too.

## 1. Two examples with a shrinking middle

Write $T_b$ for reverse-and-add on canonical numerals. Continue even after a palindrome. Powers of digits inside words denote repetition. These are literal strings, written from high to low.

```math
\begin{aligned}
A_7(k,m)={}&43042403\,0^k\,35253632\,6^m\,23624263\,6^k\,31413034,\\
T_7^{3j} A_7(k,m)={}&A_7(k+j,m-j)\qquad (j\le m).
\end{aligned}
```

The decimal formula uses four fixed 29-digit words. Keep the initial zeros in $L$.

```text
H = 10507560444570921794067230939
I = 99608683286117808245560441949
J = 89492439555429078205932769060
L = 00391316713882191754439558050
```

```math
\begin{aligned}
A_{10}(k,m)&=H\,9^k I\,9^m J\,0^k L,\\
T_{10}^{11j} A_{10}(k,m)&=A_{10}(k+4j,m-4j)\qquad (4j\le m).
\end{aligned}
```

For example, put $k=1000$ and $m=4000$. One 6,116-digit integer returns to the same **1,029 digits at each end**, every 11 additions through step 11,000. There is no palindrome anywhere in that interval, including the input. The middle eventually runs out of nines. The formula gives no conclusion about the infinite trajectory.

## 2. A criterion in every base

Fix a base $b\ge2$ and a positive number of steps $p$. Compare $d$ disjoint pairs from the ends. The initial width must be at least $2d$. These statements are equivalent.

1. For arbitrarily large $d$, some $x$ and $T_b^p(x)$ have the same $d$ opposite digit sums.
2. For some overflow schedule of length $p$, the finite exterior graph has a reachable cycle.
3. For every $d,n$, one can fix two words $P,Q$ of the same width at least $d$ so that **every** word $PZQ$, with arbitrary finite $Z$ including the empty word, has the same first and last $d$ digits at steps $0,p,2p,\ldots,np$.

The width of each fixed end in (3) is at most a constant times $1+d+np$, with the constant depending on the selected cycle. For fixed $d,n$, ends of width $w$ give $b^{D-2w}$ inputs of each width $D\ge2w$. This is a positive fraction of all inputs of that width. By the [typical delay theorem](typical-delay.md), the fraction of **these inputs** that hit a palindrome by time $np$ tends to zero as $D$ tends to infinity. Indeed, the exceptional fraction among all inputs tends to zero and we are conditioning on an event of fixed positive probability.

### Why a cycle suffices

Use the [paired column equations](paired-periods.md). A bit $g_i$ records whether step $i$ adds one digit. Starting at the exterior with zero offsets, a vertex records the offsets for all $p$ additions. A radial edge gives one pair at every phase, with the sums closed around time. Only the initial edge requires the high digits to be nonzero. Treat the initial vertex separately, even if an interior cut has the same offsets.

Statement (1) supplies arbitrarily long paths in a finite union of finite graphs. This proves (2). Take a path to a cycle and repeat it forever. At phase zero choose the digits output by the last phase. All equations still hold since the input pairs enter only by their sums. We have periodic tails at the two ends, in each of the $p$ phases. Call the radial period $r$ and put $M=b-1$.

* If no phase has all its periodic sums equal to $M$, every period contains a column that sets the carry independently of the previous carry. To realize the first $s$ pairs of the next phase it suffices to prescribe the first $s+r+1$ pairs of this phase, once $s$ is in the periodic part. The low columns are determined from the outside. On the high side the first sum unequal to $M$ just beyond the desired part fixes the entering carry. The extra digit allows for an overflow. Repeat this argument $np$ times, starting with that many spare periods and digits.

* Otherwise a whole phase has periodic sum $M$. Both carries propagate unchanged, so the next pair is constant, each digit either 0 or $M$. Equal extreme digits would persist forever in the periodic part and could never restore sum $M$. Every phase therefore has complementary constant digits there. Cutting inside the settled part gives the equations of Section 3. That construction proves (3) even though no column there resets a carry.

Finally, (3) implies (1) by taking $n=1$. The graph needs no bound on a hypothetical width of the middle.

## 3. Moving two boundaries inward

Here a bar complements every digit against $M$, a star reverses a word at its given width and brackets take its value. At the chosen cut, let $H,L$ be the two outside words of width $w$, and $H',L'$ those in the next phase. Set $B=b^w$. If the next high strip consists of the digit $Mc$, with $c$ a bit, the low one consists of $M(1-c)$. The neutral cut equations are

```math
[H]+[L^*]+1=b^g([H']+c),\qquad
[L]+[H^*]=[L']+Bc .
```

Use the auxiliary map from the [maximal repdigit problem](maximal-repdigits.md), now starting from a word of our choice. For a canonical word $P$ of length $s$ write

```math
F_b([P])=b^s+[P]-[P^*].
```

If the current high digit in the strip is $a$, take $P=H a^k\overline L$. Direct substitution gives

```math
\begin{aligned}
F_b([P])+1
 &=([H]+[L^*]+1)b^k B+B-[L]-[H^*]\\
 &=([H']+c)b^{k+g} B+(1-c)B-[L'].
\end{aligned}
```

This is exactly $[P']+1$ for $P'=H'(Mc)^{k+g}\overline{L'}$, where the power repeats one digit. Thus the auxiliary orbit itself grows indefinitely. This assertion concerns the chosen starting word for $F_b$, not its orbit from zero.

### How this gives ordinary reverse-and-add

Let $Z$ have length $m$. Put $E=\overline Z$, $D=s+m$, and $X=PZ\overline P$. Then

```math
\begin{aligned}
[X]&=([P]+1)(b^D-1)-[E]b^s,\\
[X^*]&=(b^s-[P^*])(b^D-1)-[E^*]b^s .
\end{aligned}
```

Adding gives $P'Z'\overline{P'}$ whenever $m\ge g$ and there is a word $E'$ of width $m-g$ with

```math
[E]+[E^*]=b^g[E'],\qquad Z'=\overline{E'}.
```

If $Z=M^m$, then $E$ consists of zeros. We get the identities of Section 1 by following all phases. In base seven the coefficient starts with `43042403`, then $k$ zeros and `35253632`. In decimal it starts with $H$, then $k$ nines and $I$. The two outside strips each gain as many digits as the middle loses.

For an arbitrary interior word $Y$, start with $Z=M^t Y M^t$. The deficit $E$ has at least $t$ zeros at either end. Its sum with its fixed-width reversal is divisible by $b^t$ and is strictly below $b^{m-t+1}$. For $t\ge1$ the required division is exact and fits. Its result has at least $t-1$ zero places at either end, with room for the remaining interior. Thus $t=np$ protects every step through $n$ rounds. Taking $k\ge d$ proves the remaining case of (3).

## 4. Scope and verification

In [base seven](seven-matches.md) the permissible periods through 42 are exactly the multiples of 2 or 3. In [decimal through 47](decimal-depth.md) they are exactly the multiples of 8, 11 or 12. The five basic constructions work at all their multiples. They do not by themselves give a classification beyond the searched ranges.

The [fixed outer words](../results/return_frames.json) disagree at a reflected digit in every phase. Thus these particular constructions avoid palindromes throughout the protected interval for **every** filling. In the 2-, 8- and 12-step cases one full guard block at either end per step suffices. In the 3- and 11-step cases the complement calculation above provides the guard.

[Lean](../formal/SlidingEnds.lean) proves the general one-step rules and their iteration. The [seven instantiated theorems](../formal/ReturnFrames.lean) check both exact identities and all five families with arbitrary fillings. [Two kernels](../results/return_frames_lean.json) replay their export. The finite-graph equivalence and the probability argument in Section 2 are mathematical arguments on this page.

```sh
python3 -B -I scripts/return_frames.py
python3 -B -I scripts/return_frames.py --lean
```
