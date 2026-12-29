# Integer gluing for arbitrary histories of 53-step blocks

**English** · [简体中文](decimal-projection.zh-CN.md) · [Topic index](topics.md)

Fix the following growth pattern, read from left to right. This is the [53-step return](decimal-53-record.md) in the phase beginning just after the first four flat steps of the lexicographically least rotation. A one denotes growth. Each block has 21 gains and 32 flat steps. Only the growth bits repeat. **The two boundary histories and the endpoint sums need never repeat.**

```text
10101001010100101000100010101001001110000111000110000
```

## 1. Projecting the column equations

Use [the signed offsets](decimal-panel.md) at successive cuts $(a_i,c_i),(b_i,e_i)$, with $i$ indexing time from zero. Put $d_i=10$ at a gain and $d_i=1$ at a flat step. Eliminating the two output digits gives

```math
(d_i+1)q_i-d_iq_{i+1}=f_i,\qquad
f_i=b_i-10a_i+d_i(10e_i-c_i).
```

First allow arbitrary integer right hand sides and unrestricted integer sums. Define

```math
\begin{aligned}
C&=2^{21},\quad A=2^{11}11^{21},\quad B=5^{21},\\
H&=CA=\prod_i(d_i+1),\quad D=CB=\prod_i d_i,\\
w_i&=\prod_{j<i}d_j\prod_{j>i}(d_j+1),\qquad
G(f)=\sum_{i=0}^{52}(w_i/C) f_i .
\end{aligned}
```

Every $w_i$ is divisible by $C$ in this phase. The [suffix check](../formal/SignalProject.lean) proves this for arbitrary input. The last coefficient $w_{52}/C=B$ and the first coefficient $w_0/C=A/11$ are coprime. Multiplying the rows by these normalized weights cancels all interior variables.

```math
Aq_0-Bq_{53}=G(f).
```

## 2. When does the projected equation lift?

For prescribed integers $a,b$ at the ends, a full integer solution exists **if and only if** the following two tests pass.

1. The projection gives $Aa-Bb=G(f)$.
2. There is a solution of the original 53 rows modulo 8 whose starting value has parity $a\bmod 2$. Leave its final residue free.

For sufficiency start the exact recursion at $a$. At a gain the necessary factor of five follows from the remaining projected equation. Indeed the suffix product of the $d_j+1$ is a unit modulo five, while all the terms after this step have a factor of ten.

To supply the factor of two, assign a demand $r_{53}=1$ at exit. Work backwards with

```math
r_i =
\begin{cases}
r_{i+1}+1 & d_i=10,\\
\max(0,r_{i+1}-1)&d_i=1 .
\end{cases}
```

Here $r_0=1$ and every demand is at most 3. If the exact value agrees with the modular path modulo $2^{r_i}$, the next division is integral and the next pair agrees modulo $2^{r_{i+1}}$. The endpoint equation determines the exit, including its parity. See [the induction](../formal/SignalIntegral.lean).

This proves two infinite versions. For an arbitrary sequence of prescribed block endpoints, check the projected equations and a single infinite modulo-eight path with just the initial parity specified. Equivalently run the two tests separately in each block with its prescribed endpoints. [Lean](../formal/SignalProject.lean) proves both versions.

Both safeguards matter in the unrestricted integer problem. Numbering positions from zero, take $f_{34},\ldots,f_{39}$ equal to the following six entries and all others zero.

```text
-20  12  16  0  0  -4
```

Zero endpoints work in the projection and a zero path works modulo 4. The rational path starting at zero runs through $2,1,-1/2,-1,-2,0$. No integer solution exists. Conversely the [parity example](../results/decimal_signal.json) has endpoints 3 and 0, all entries divisible by 8 and $f_0=8$. The first exact division would give $(33-8)/10$. The zero path has the wrong entrance parity.

## 3. Restoring decimal digits

Since $18B<A$, bounds on the last sum leave at most one pair of endpoints. Compute

```math
q_0=\left\lceil G(f)/A\right\rceil,\qquad q_{53}=(Aq_0-G(f))/B.
```

Reject nonintegral or out-of-range endpoints. Run the modulo-eight test. Recover $h_i=(q_i+10a_i-b_i)/d_i$ and $l_i=q_i+c_i-10e_i$. The integer recursion guarantees divisibility. Check $0\le q_i\le18$ and $0\le h_i,l_i\le9$ at each step. The cut bounds are part of the input convention. Adjacent blocks must have matching exit and entrance sums.

These tests are necessary and sufficient for an infinite **interior column**. See [the digit equivalence](../formal/SignalBoxes.lean) and [the one-sided theorem](../formal/DecimalProject.lean). A whole number still requires all neighboring columns and the edges in the [six-step criterion](decimal-panel.md).

## 4. Neutral cuts and an exact odd test

A neutral cut has the form $(d_is_i-1,s_i)$ with $s_i\in\{0,1\}$. Every neutral cut is unaligned, so its presence anywhere rules out a palindrome at the next addition. If the two histories of a column are neutral with bits $s_i,t_i$, the shifted sums $z_i=q_i-9$ obey

```math
d_i z_{i+1}=(d_i+1)z_i+11d_i(s_i-t_i).
```

On growth, $z_i$ is a multiple of ten in $[-9,9]$, hence zero. The next value must be zero as well. Zero propagates both ways through flat steps. Consequently a legal column spanning a gain has identical histories and constant sum nine. Conversely equal histories give $h_i=9s_i$ and $l_i=9(1-s_i)$.

For $n>0$ blocks close just the **linear** system in time by asking for the final residue to equal the initial one. Put $N_n=A^n-B^n$. The [exact odd test](../formal/DecimalSignal.lean) says that the system modulo $N_n$ has a closed solution if and only if the original decimal column is legal, even with its two time endpoints left open. This equivalence is special to neutral cuts.

One way to see the arithmetic is to normalize each block into a label

```math
g(s)=\frac{1}{5C}\sum_i w_i d_i s_i,\qquad
0\le g(s)\le7352596628446452668854039 < (A-B)/2 .
```

The extra five comes from the first gain. [Lean](../formal/SignalLabel.lean) checks the bound and injectivity. For the latter, an equal weighted sum gives an exact path with equal endpoints for the recurrence divided by 11. The [suffix divisibility](../formal/SignalBlock.lean) and [uniform bound](../formal/SignalBound.lean) give an integer entry with absolute value below five. The next gain forces zero. A nonzero integer at a flat step cannot become zero by doubling and adding a bit difference.

For multiple blocks the difference numerator is $\sum_{r=0}^{n-1}A^{n-1-r} B^r(g(s_r)-g(t_r))$. The omitted factors $55C^n$ are units modulo $N_n$. Its absolute value is below $N_n/2$, so a zero residue gives an exact zero. To deduce equality of all labels one must still exclude cancellation between blocks. The same suffix and bounded-path argument applies over the entire $53n$-step word.

The [SAC and ATG interpretation](decimal-synthetic.md) treats nonperiodic histories as well. The [ambiguity bounds](decimal-hidden.md) quantify what goes wrong at smaller moduli.
