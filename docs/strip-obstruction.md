# Why coprime output periods fail from base three onward

**English** · [简体中文](strip-obstruction.zh-CN.md) · [Topic index](topics.md)

Here is the necessity proof for the [two-period criterion](strip-periods.md). Assume two nonconstant words $L,H$ of coprime periods satisfy the column equations indefinitely. Since every pair of phases occurs by the Chinese remainder theorem, **every** independent alignment admits an infinite carry sequence.

## 1. Reduction to small bases

Write $n=b-1$. In one column either the output digits differ by at most one, or they are $0,n$ in some order. Without the latter possibility, every letter on each side must be within one of **all** letters on the other side. Since both words vary, they use the same pair of adjacent digits. Then $d_i=c_{i+1}$ and

```math
H_i-L_i=c_{i+2}-c_i .
```

The sum of the right side over any prefix is bounded. Hence the means agree. Their common denominator in lowest terms divides both periods, forcing an integer strictly between consecutive integers. This is the [mean argument](../formal/Overlap.lean).

Put $X=H$ and $Y=n-L$ digit by digit, complementing both words if needed so that both contain zero. Pack the two carries into $p_i=2(1-d_i)+c_i$. For a transition $p_i=2a+f$ to $p_{i+1}=2A+F$, with all four components bits, the [test](../formal/RibbonCore.lean) is

```math
X_i+Y_i+f+A=b(a+F),\qquad 0\le n-Y_i+bF-f\le2n .
```

Align two zeroes which are each followed by a positive digit. They force the transition $0\to0$. Each following digit is at least $b-2$ because it can also face zero. Their sum is at most $b$, so $b\le4$. In base four both next digits equal two. Each letter can face both zero and two, hence belongs to $\lbrace0,2\rbrace$. A mismatch forces equality two slots later by three applications of the column test. Aligning the same opposing letter with any two equal letters shows that advancing by two is a function of the letter alone. Periodicity makes this a permutation, so both words have period four, contradicting coprimality. [Lean proof for larger bases](../formal/RibbonLarge.lean).

## 2. A finite reduction in base three

Record the length-three windows in each cyclic word. Of the 729 ordered pairs of triples, 393 pass the three column tests from at least one of the four states. Each side has an anchor triple starting with zero followed by a nonzero digit, giving 36 anchor pairs.

Remove triples incompatible with the opposite anchor. In the graph where successive triples overlap in two positions, every triple in an actual period must be reachable from the anchor and able to return to it. If two remaining triples are incompatible, split into two cases by excluding one or the other and repeat. The [generated proof](../formal/RibbonTable.lean) has 38 such splits. [The reachability checks](../formal/RibbonMasks.lean) certify every deletion. The remaining possibilities are below.

1. One side alternates `01`, with two choices of side. Align both phases against the other word at once. Every valid 15-column walk through the 16 joint states has equal letters at positions 3 and 11, numbered from zero. The other word has period eight.
2. Both sides repeat rotations of `0121`. Both have period four.
3. Both words consist of `012` separated by at least two ones, or both are digit complements of such words. Complementation reduces these last two cases to one.

The [alternation and rotation proof](../formal/RibbonAlternating.lean) rules out the first two items because each supplied period must be even. It remains to treat arbitrary runs of ones in the third.

## 3. Distances between zeroes

Take any gap $d$ between consecutive zeroes of $X$ and any gap $e$ of $Y$. Both are at least five. In the following, `12` means the aligned pair $(X_i,Y_i)=(1,2)$. Two consecutive `11` pairs restore the entering state. The [gap proof](../formal/RibbonPulse.lean) uses three alignments.

- If $d\le e$ and $d$ is odd, start with `20 11 12`. These leave state zero. An even number of `11` pairs leads to `01`, which cannot start at zero.
- If $e\le d$ and $e$ is odd, align the next `2` on the first side with the next zero on the second. The stretch `12`, then an even number of `11` pairs, then `01 11 20` is impossible. The last three pairs need state three and the first pair cannot leave it.
- If $\min(d,e)$ is even, align the initial zeroes. The first four pairs `00 11 22 11` leave state zero. An even number of `11` pairs restores it. The next pair cannot contain just one zero.

Hence $d=e$ for **every** choice of gaps. Their common value divides both periods. This completes the [obstruction](../formal/RibbonObstruction.lean).

## 4. Independent checks

The [checker](../scripts/strip_periods.py) reconstructs the ternary partition, checks [literal additions](../results/strip_periods.json) and can replay the exported theorems through Lean and Nanoda. Both reject a changed proof of the finite criterion in the [replay report](../results/strip_periods_lean.json).

```sh
python3 scripts/strip_periods.py
python3 scripts/strip_periods.py --lean
python3 -m unittest tests.test_strip_periods
```
