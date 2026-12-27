# Digit growth from two pairs and the four exceptional distances

**English** · [简体中文](dyadic-rates.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Continue reverse-and-add $T_b$ through palindromes. Write $\ell_t$ for the number of digits after $t$ additions. For an integer $L\ge7$, let $P=2^L$, $P/2\le b\lt P$ and $d=P-b$. The [one-pair bound](universal-exterior-growth.md) allows $L$ additions per new digit in the long run. The table gives smaller upper bounds $A$ on the waiting time for many bases. They apply to every positive integer.

| Distance $d$ | $A$ | Example bases at $L=7$ |
|---|---:|---|
| $1\le d\le P/4$, except the next two rows | $L-1$ | 96–108, 110–124 |
| $2$ or $P/8+3$ | $L-1/2$ | 109, 126 |
| $1$ or $3$ | $L$ | 125, 127 |
| $P/4\lt d\le P/2$ | $L$ | 64–95 |

For instance, every positive integer in base 126 gains at least **two digits per 13 additions** in the limit inferior. Even when $d$ is a power of two, a case left open by the [earlier estimate](dyadic-growth.md), the first row applies from $d=4$ up to $P/4$.

## 1. Finite time and returns

For any $t\ge0$ and initial width $\ell_0\ge4$,

```math
t\le A(\ell_t-\ell_0)+L+2.
```

For any positive starting integer $n$, including shorter inputs,

```math
t\le A\ell_t+L+2+\max(0,b^3-n),\qquad
\liminf_{t\to\infty}\frac{\ell_t}{t}\ge\frac1A.
```

In particular, an indefinitely repeatable return with $g$ added digits every $p$ additions requires $p\le Ag$. Repeat it arbitrarily often to remove the additive constant. In base 109 this rules out a seven-step return adding just one digit, as well as a 14-step return adding two. It says nothing by itself about palindrome avoidance.

## 2. What is sharp

Take the [local graph](growth-means.md) with two pairs. A vertex records the two outer sums of opposite digits. At each step the carry arriving from the interior is free. Every sufficiently wide integer trajectory follows a path in this graph. If $p$ counts edges and $g$ counts length increases on a closed walk, then

```math
\begin{aligned}
(\forall\ \text{cycles},\ p\le (L-1)g)
&\iff 4\le d\le P/4,\quad d\ne P/8+3,\\
(\forall\ \text{cycles},\ 2p\le (2L-1)g)
&\iff 2\le d\le P/4,\quad d\ne3.
\end{aligned}
```

Thus exactly $P/4-4$ bases in the interval save at least one whole addition. Another two save exactly half an addition. In the final three rows of the table, explicit [cycles](dyadic-cycles.md) attain the bound in this graph. The first row can admit a stronger estimate. For example the [exact graph counts](../results/dyadic_rates.json) for bases 64–127 give **20** bases saving exactly one step and **8** saving more. A free-carry cycle need not extend to a trajectory of integers.

## 3. Why the initial constant suffices

Let $x=(s,q)$ be the sums immediately after an increase. A [gap](dyadic-cycles.md) consists of $t$ quiet steps followed by the next increase to $y$. The reset condition $q\lt b+s$ holds after every increase. The proof assigns a nonnegative integer $F$ at each reset with

```math
2(t+1)+F(x)\le2A+F(y).
```

The unfinished final gap satisfies $2t+F(x)\le2L+2$. At the very start the reset condition can fail. The initial gap still satisfies $2(t+1)\le2A+2+F(y)$. Sum and cancel all intermediate terms. For inputs shorter than four digits, each addition strictly increases the integer until its value reaches at least $b^3$.

## 4. Verification

[Lean](../formal/DyadicRate.lean) proves the finite-time statements. The [classification](../formal/DyadicCycles.lean) includes both directions in the local graph. [Both checkers](../results/dyadic_rates_lean.json) replay the proofs and reject a damaged proof. Independently, Python regenerates the sharp cycles through base 16,383. The optional C++ search computes both extremal means for every base from 64 to 255. Python checks all graph ranks, inequalities and cycles.

```sh
python3 scripts/dyadic_rates.py
xmake -b growth_means
python3 scripts/dyadic_rates.py --search --lean
```
