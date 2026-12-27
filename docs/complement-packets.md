# Symmetric packets preserve every palindrome time before a shift

**English** · [简体中文](complement-packets.zh-CN.md) · [Topic index](topics.md)

Let $H$ be a length-$a$ word in base $b\ge2$, with nonzero first digit. Put a bar over a word to replace each digit $d$ by $b-1-d$. Suppose $X=H\overline H$ reaches $bX$ in $p\ge1$ additions. The following operation preserves the shift and **all palindrome times from 0 through $p-1$**.

Form a packet by inserting $g$ copies of the largest digit between the two blocks. Join packets by runs of zeros. The alternating list of insertion lengths and gap lengths must read the same in both directions. Every length can be zero.

```math
P_g=H(b-1)^g\overline H,\qquad
Y=P_{g_1}0^{h_1}P_{g_2}\cdots 0^{h_{j-1}}P_{g_j}.
```

Here exponents on digits denote repetition. There is no bound on the delay, packet count or block length. This includes both [decimal tenfold constructions](decimal-tenfold.md). For the cubic bases below this construction also gives **every** solution of the specified delay.

## One multiplier for a whole word

Let $B=b^a$, let $u$ be the value of $H$ and let $v$ be the value of its reversal using exactly $a$ digits. The values of a packet and its reversal are

```math
(u+1)(Bb^g-1),\qquad (B-v)(Bb^g-1).
```

The palindrome condition on the lengths makes the powers of $b$ at which the packets occur identical in the two orientations. Thus $Y$ and its reversal have a common positive factor $S$, with coefficients $u+1$ and $B-v$. Their sum changes $u$ to $u+B-v$ whenever this is still below $B$. The palindrome test simply compares the two coefficients.

To see why the new block always fits before step $p$, consider $X$ alone, with $S=B-1$. Its width stays at $2a$ until the last addition. A block value at least $B$ would give at least $B^2-1$, so the only candidate is the all-maximal word. Its next value would be $2(B^2-1)$, forcing that step to be the shift. Then $b$ divides 2, so $b=2$ and $X=B^2-1$, impossible for complementary halves. This also handles an input ending in zero.

At the last addition the two coefficients sum to $b$ times the initial coefficient because this holds for $X$. Multiplication by $S$ proves the same shift for $Y$. See the Lean proofs of [factorization](../formal/PacketFactor.lean), the [upper boundary](../formal/PacketRange.lean) and [transport](../formal/PacketLift.lean).

## A complete family with twelve-digit minimum

Take $p\ge3$, $m=2^{p-1}$ and $b=(m+3)m(2m+1)/2-1$. Set $s=m^2+7m/2$ and $t=s-m-2$. Use the following six digits.

```math
H=[1,1,s,b-t-2,t,b-s-1].
```

For example, in base 125 the first word is $[1,1,30,99,24,94,123,123,94,25,100,30]$. Three additions append a zero. No iterate before that shift is palindromic. The [general construction](../formal/ShiftLanguages.lean) gives a solution at every width $D\ge12$ by inserting $D-12$ copies of the largest digit.

Put $n=s+t+2$. After one addition the upper block is $[s+1,b-t,n,b-n,t-1,b-s-2]$. For $2\le i<p$, let $k=2^{i-2}$. The upper block is

```math
\begin{aligned}
&[z,b-v,w-1,b-w,v-1,b-z],\\
&z=k(2s+3),\quad v=2kt,\quad w=k(2n+1).
\end{aligned}
```

These parameters double until $2z=b+1$, $2v+s=b+1$ and $2w+t=2b$. The next addition completes the shift. The first and last digits of this block sum to $b$, so it cannot equal its reverse complement. At step one the middle pair has the same obstruction. The [block calculations](../formal/PacketCubic.lean) and [induction](../formal/PacketDelay.lean) prove sufficiency without graph enumeration.

For necessity, the [symbolic classification](shift-languages.md) checks the entire reduced machine against `packets` in [the verifier](../scripts/shift_languages.py). It reads six pairs matching $H$ with the reverse of its complement. It then accepts any number of maximal pairs. Continuing requires six pairs in the opposite orientation, then any number of zero pairs. These two phases alternate. Closure at either run allows an optional single central digit of the same kind. This is exactly the symmetric list rule. The [counting function](shift-rank.md) follows from six compulsory pairs per phase and a free run after each phase.
