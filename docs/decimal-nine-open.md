# A nine-step construction for every middle length

**English** · [简体中文](decimal-nine-open.zh-CN.md) · [Topic index](topics.md)

**Finite result.** For every integer $r\ge0$, at least $10^{20499994+r}$ positive integers of **exactly** $33333340+r$ decimal digits have no palindrome at any time from 0 through **100,733,743**. A more precise lower bound is $B_r\,10^{20499996}$ with $B_r$ as in the table below.

The [earlier three-step count](decimal-pell-lift.md) at these same lengths and times was $3\cdot10^{18027210+r}$. The new inputs reach a common pair of outside blocks on step nine. A [separate finite certificate](decimal-guard.md) then applies to the entire interval, with [13 more steps](decimal-reach.md) in which the first unequal pair may move.

## 1. An unconditional count at time nine

Let $T$ add the decimal reversal. For integers $D\ge29$ and $r\ge0$, put $L=2D+r$. There are at least

```math
B_r\,10^{E(D)},\qquad E(D)=\lfloor123(2D)/200\rfloor-8
```

distinct $L$-digit starts $x$ which are nonpalindromic at times 0 through 8 and reach the following form at time nine. Juxtaposition denotes concatenation, $U$ is the block `10755470` and $V$ can contain leading zeros.

```math
T^9(x)=U\,0^{D-8}\,V\,0^{D-8}\,U.
```

| Extra digits $r$ | Factor $B_r$ | How the middle is obtained |
|---:|---:|---|
| 0 | 1 | Accept an empty middle. |
| 1 | 1 | Use a three-digit middle that produces a zero pair. |
| 2, 3 | 17 | Use the previous two cases one pair deeper. |
| $r\ge4$ | $153\cdot10^{r-4}$ | Choose two pairs and allow all $r-4$ remaining digits. |

These counts concern **starting integers**. They give no lower bound on the number of different ninth images. For example, one 62-digit start reaches the displayed form with $D=29$ and `042322313` as its middle.

```text
99691989505173019972995533558880000000005000070000000000000030
→ 1075547000000000000000000000004232231300000000000000000000010755470
```

## 2. Why two extra pairs suffice

Use the even graph in the [nine-step proof](decimal-nine.md) at **all** widths. Fix its eight outer pair sums and set $j=D-8$. The graph needs to force $j$ output zeros at each end of the middle. It leaves the innermost output unrestricted.

At depth zero there are eight accepting vertices. At each one a specific state admits a first sum of either 8 or 10, chosen for that state. The next sum may be 7 or 8. Both first sums have nine ordered splits. The next sum has eight or nine. This gives $9(8+9)=153$ choices, followed by **every** word of the remaining width.

To check the claim, call the two sums $q,z$ in outside-first order. In one addition the low pair comes from the last two digits of $10z+q+a$. For each possible carry $c=0,1$ from the middle check that

```math
0\le10q+z+c-100b<100.
```

Read this value in two digits for the high side, accounting for any delayed digit. Form the next two sums and repeat for nine rows. [Lean proves](../formal/NineForce.lean) that testing both carries always covers the actual one, even though some combinations need never occur. This proves the last row of the table via [the split count](../formal/NineFree.lean).

For one extra digit use the eight vertices with first-level count 11. Each has a three-digit choice with centre 2 and pair sum 2 or 11, or centre 4 and pair sum 8 or 17. The alternatives at the selected centre give $3+8=11$ or $9+2=11$ ordered inputs. [The literal check](../formal/NineSingle.lean) produces a zero at each end of the ninth image, giving the required first-level count.

All four cases then use the [same growth inequality](../formal/NineOpenRate.lean). Before rounding to a decimal exponent the bound is

```math
B_r\cdot7938000\cdot1831108351686458958070\cdot17^{D-29}.
```

For two or three extra digits, increment $D$ by one and reduce $r$ by two. This multiplies the raw count by 17. Move one required zero on each side into $V$ to recover the requested output. [The proof for every length](../formal/NineAccess.lean) also gives $B_r\ge10^{\max(0,r-2)}$.

## 3. Joining the long calculation at the correct time

Take $D=16666670$. At time nine every output above has first $D$ opposite sums

```math
1,7,11,10,10,11,7,1,\underbrace{0,\ldots,0}_{D-8}.
```

Why can we start the old calculation here? Its initial family contains two copies of 196 spaced $2D+3$ places apart. They are still separated at step nine, when they give two copies of $U$ with exactly the indicated first $D$ sums. At every row of the [guard calculation](decimal-guard.md) the state consists of $m$ fixed sums followed by a set of tails of length $h$, with $m+h\le D$. In a step the new tail length is at most $m+h-m'$ where $m'$ is the new number of fixed sums. The genuine double copy occurs in this state. Every new output above therefore satisfies that same state at time nine, whatever its middle. No inversion of the earlier nine rows is required.

The initial digit of $U$ differs from its last. There are $100733743-9=100733734$ further additions to cover. The original computations give exactly this remaining guarantee, including the change of reference at 100 million and the final 13 steps. Counting the first nine a second time would overstate the bound.

## 4. What was checked

[Inputs and examples](../results/decimal_nine_open.json) · [Window theorem](../formal/NineWindow.lean) · [Kernel replay](../results/decimal_nine_open_lean.json)

* `Nine.Open.many` and `Nine.Open.all_widths` give the unconditional count at step nine.
* `Nine.Open.long` is conditional on protection of **all** middles of this form for 100,733,734 more additions. The finite computation supplying that hypothesis is separate from the kernel replay. There is no assertion of an infinite decimal delay.
* Lean and Nanoda each checked 17,958 declarations and both rejected a damaged proof of `Nine.Open.all_widths`.

```sh
python3 -I -B scripts/decimal_nine_open.py
python3 -I -B scripts/decimal_nine_open.py --lean
python3 -B -m unittest tests.test_decimal_nine
```
