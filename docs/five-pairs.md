# A five-pair obstruction in Mersenne bases

**English** · [简体中文](five-pairs.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Put $b=2^L-1$, $L\ge5$. Write $\ell_t$ for the base-$b$ length after $t$ ordinary reverse-and-add steps. Continue even after a palindrome. For every positive integer,

```math
\boxed{\displaystyle\liminf_{t\to\infty}\frac{\ell_t}{t}\ge\frac{22}{22L-1}>\frac1L.}
```

If the initial width is at least ten, the stronger finite statement is $22t\le(22L-1)(\ell_t-\ell_0)+22L+21$. The strict improvement over $1/L$ first appears with **five** pairs of opposite digits in the [local graph](growth-means.md). Four pairs still admit a loop at exactly $1/L$. This settles another exceptional family of the [two-pair bound](dyadic-rates.md). The [exact streak theorem](mersenne-caps.md) gives stronger growth bounds for this entire family.

## 1. What five pairs remember

Write $(s,q,u,v,w)$ for the five sums, from outside in. In one step, add each sum to the incoming carry separately on the high and low sides. The low side starts with zero carry. The carry entering the fifth pair from the interior is free. This allows every genuine trajectory with at least ten digits. When length increases, pair the new leading 1 with the last digit and shift the high side by one position.

A gap starts at the initial number or immediately after an increase. It ends on the next increase. If a gap takes $a$ steps and the outer sum changes from $s$ to $s'$, set $c(s)=1$ for $s\ge2$ and $c(1)=0$. Then

```math
a+c(s)\le L+c(s').
```

Indeed, on each step of unchanged length the outer sum doubles and may gain one. The sum $S$ just before growth is at most $2b-2$, and satisfies $S=b$ if $s'=1$. Hence the inequality. Call equality **tight**. Every tight gap starts with $s\le3$. In four pairs, start at $(2,1,2b-7,2b-15)$ and supply the inner carries $0^{L-2}10$ in chronological order. This closes a tight loop with a single increase on the last step, as [proved in Lean](../formal/FifthCycle.lean).

## 2. Why no 22 gaps can all be tight

Number the gaps $0$ through $21$, with subscript $i$ denoting the state just before gap $i$. We retain only necessary conditions. The cutoffs below suffice for the bound. We do not assert they are optimal.

| Index $i$ | Forced condition | Lean proof |
|---|---|---|
| 1–20 | Both endpoints satisfy $s\le3$ and the reset inequality $q\lt b+s$. | [Inner gaps](../formal/FifthLane.lean) |
| 5–14 | $s_i=2,\ q_i=1$ | [Eliminate the excursions](../formal/FifthRoute.lean) |
| 5–12 | $u_i=2b-7$ | [Third pair](../formal/FifthThird.lean) |
| 5–8 | $13\le 2b-v_i\le15$ | [Fourth pair](../formal/FifthFourth.lean) |
| 5–7 | The three gaps impose incompatible conditions on the fifth pair. | [Contradiction](../formal/FifthStop.lean) |

The first reduction must allow excursions through outer sums $2,3,1$. Entering 3 in the interior forces the preceding second sum to be 5 or 7. The third pair then constrains the exit through 1 so strongly that the next transition cannot continue the streak. In base 31 the four quiet steps leading into 3 require a [separate calculation](../formal/FifthSwitch.lean). Once $s,q$ stabilize, the next third sum must be between $2b-8$ and $2b-6$. Requiring it to stay in this window forces the previous one to equal $2b-7$.

For the last step of the argument put $d_i=2b-v_i$. After traversing one of the three remaining gaps, $w$ is at least $b-9$. If $d_6\ne14$, the second gap then forces $w_6=b-1$ and $w_7\ge b$. This excludes $d_7\ne14$. Yet entering $d_7=14$ forces $w_7=2b-8$, which the third gap cannot accept. If $d_6=14$, the first gap gives $w_6+7\le2b$. The second then gives $d_7=15$ and $w_7\ne b-1$, again impossible.

Therefore each disjoint group of 22 gaps saves at least one step. Sum the inequalities, cancel the intermediate $c$ terms, and allow at most $L-c(s)$ steps for the unfinished gap. This gives the finite statement. Every positive orbit eventually has ten digits or more because it increases strictly.

## 3. Verification

[Counting](../formal/FifthCount.lean) and [the ordinary digit theorem](../formal/FifthDigits.lean) were checked by [Lean and Nanoda](../results/five_pairs_lean.json). Both also rejected a deliberately damaged proof. The separate finite searches do not enter this proof.

```sh
python3 scripts/five_pairs.py --lean
```
