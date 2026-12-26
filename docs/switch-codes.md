# From one paired return to exponentially many disjoint trajectories

**English** · [简体中文](switch-codes.zh-CN.md) · [Topic index](topics.md)

## 1. A construction that needs no second search

**★ Tab Ye · LychrelF.** Suppose we have a paired return with
complementary runs, a fixed mismatch in every phase and the local
identities in Section 2. The center itself supplies a second way
to extend the runs. This gives exponentially many trajectories that
avoid palindromes forever, including at time zero. Even at different
times, two trajectories in the count cannot share an integer.

Let $D_0$ be the initial length with no padding and $m$ the longer of
the two center lengths. For **each** $D\ge D_0$ the number of disjoint
trajectories with a representative of exactly $D$ digits is at least

```math
F_m\!\left(\left\lfloor\frac{D-D_0}{2}\right\rfloor\right),
\quad F_m(0)=1,\quad F_m(n)=0\ (n<0),\quad
F_m(n)=F_m(n-1)+F_m(n-m)\ (n>0).
```

For example, in **every power-of-two base** we may take $D_0=8$ and
$m=5$. At 200 digits the bound is **267,347,509,271**. For the
[third quinary example](quinary-orbits.md) we can use five consecutive
weights, obtaining **100,017,707,001,094** at 3,000 digits.

The [catalogue of checks](../results/switch_codes.json) contains 178
returns in 148 bases. The entries include different phases and
overlapping families. Do not add their counts without separating
their trajectories. In some bases the [closed-walk counts](paired-orbits.md)
grow faster. The advantage here is a uniform recipe and proof
given just the starting identities.

## 2. Local hypotheses

Use brackets for value, a star for fixed-width reversal, and
$`S(U)=[U]+[U^*]`$. Write $n=b-1$. At a phase the unpadded number
is $XMY$. Both ends have width $w>0$, the leading digit is
positive, and $`X\ne Y^*`$. The center $M$ has length $2R$ (short)
or $2R+1$ (long), with fixed $R\ge0$. The ordinary padding digits
are $a$ on the left and $n-a$ on the right, where $a$ is zero or $n$.

Take the next phase to be $X'NY'$ with padding $nc,n(1-c)$,
where $c$ is a bit. Set $A=b$ in a short-to-long step and $A=1$
otherwise. Set $B=b$ in a long-to-short step and $B=1$ otherwise.
The required identities are

```math
\begin{aligned}
[X]+[Y^*]+1&=AB([X']+c),&
[Y]+[X^*]&=[Y']+b^wc,\\
A b^{|M|}&=B b^{|N|},&
S(M)+(Ac-1)b^{|M|}+1-B(1-c)&=B[N].
\end{aligned}
```

These are the [paired equations](paired-periods.md) with the new
pair on a long-to-short step taken out of the next center. An
infinite sequence satisfying the conditions suffices. A finite
cycle is one way to provide it.

## 3. Two letters

Complementing a word replaces each digit $d$ by $n-d$. Let
$m=2R+1$. For a binary code $u$, read from outside in, use
the numeral $X E(u) Y$ defined by

```math
\begin{aligned}
E(\epsilon)&=M,\\
E(0u)&=a\,E(u)\,(n-a),\\
E(1u)&=P\,\overline{E(u)}\,Q,\\
(P,Q)&=\begin{cases}
(M,M)& |M|=m,\\
(M(n-a),aM)& |M|=m-1.
\end{cases}
\end{aligned}
```

The first letter adds one padding pair. The second wraps a block
of width $m$ on each side and flips the orientation of the interior.
**One addition preserves the code**, except that a long-to-short
step puts a single 0 in front. The mismatch at the ends therefore
persists forever.

To check the assertion put $\alpha=Ac-1$ and $\beta=1-B(1-c)$.
For a wrapper $(P,Q)$ of common width $l$ set $L=b^l$. The identity
for the inner word has bit $h=c$ for the first letter and $h=1-c$
for the second. Indeed the complementary identity follows by
$S(\overline U)=2(b^{|U|}-1)-S(U)$. Expansion of the concatenations
reduces the step to

```math
\begin{aligned}
[P]+[Q^*]+L\alpha&=A[P']+Ah-1,\\
[Q]+[P^*]+\beta&=B[Q']+L(1-B(1-h)).
\end{aligned}
```

For the short letter substitute the single digits directly. For
the switch put $K=b$ on a short row and $K=1$ on a long row.
Then $AK'=BK$ and

```math
[P]+[Q^*]+1=K(S(M)+1),\qquad
[Q]+[P^*]+b^{|M|}=S(M)+K b^{|M|}.
```

Substitution of the core equation gives both identities. Induct
on the code. Finally restore the ends using Section 2. If $B=b$
the outgoing body gains the two extra digits $nc,n(1-c)$,
which is exactly a new 0. This explains why the switch works
even when the two center lengths differ.

## 4. Reading the code after a meeting

At a long phase the body determines the entire code. The empty code
is shortest. Equal leading letters can be cancelled, undoing the
complement when necessary. Suppose instead that `1u` and `0v` agree.
The first body starts and ends with $M$. The second has $j>0$
initial zero letters followed by the switch or the empty code, so
its left side starts with $a^j M$ and its right side ends with
$M(n-a)^j$. Comparing the first $m$ digits forces every digit of
$M$ to be $a$, by induction in steps of $j$. Reading from the other
side forces every digit to be $n-a$. These digits differ and the
long center is nonempty. No assumption about its first digit is needed.

Give 0 weight one and 1 weight $m$. Two codes of equal total
weight have equal digit lengths at every common time. They can
meet only at the **same** time. Otherwise, determinism after the
meeting gives an eventually periodic length sequence, impossible
since positive reverse-and-add strictly increases the value. For
the same reason a long phase must occur again. Continue to it,
read the two codes and cancel the identical new zeros. The original
codes were equal.

There are $F_m(k)$ codes of weight $k$ by splitting off the first
letter. They all start at $D_0+2k$ digits and pass through every
larger length since an addition gains at most one digit. This proves
Section 1. For an elementary exponential bound, each group of weight
$m$ can be either a single 1 or a string of $m$ zeros. Fill the
unused weight with zeros. Thus $F_m(k)\ge 2^{\lfloor k/m\rfloor}$.

## 5. All powers of two

Let $b=2^s$ with $s\ge1$. Use overflow and carry strings both
equal to $(0^s1)^2$. The two halves of the cycle have the same
ends, first $10,00$, then $(t,t),(t-1,t)$ for
$t=1,2,4,\ldots,b/2$ in order. Entries in parentheses are digit
lists. The two center columns below give the first and second halves.
The incoming padding is determined by the preceding carry, including
the wrap at the beginning.

| Row | Short center | Long center |
|---|---|---|
| First | $(n,n,n-1,n)$ | $(n,n,n-1,n,0)$ |
| $2t<b$ | $(b-t,n-t,n-t,n-t)$ | $(0,b-t,n-2t,n-t,n)$ |
| $2t=b$ | $(b-t,n-t,n-t,n-t)$ | $(0,t-1,n,t-1,n)$ |

These formulas include $b=2$, where the intermediate range is
empty. Substitution verifies Section 2, with an overflow on each
last row. For example, the unpadded initial binary word is `10110100`.
The single switch puts `11010` and `11101` around `0010` between the
ends. Thus the new numeral is `10 11010 0010 11101 00`.

## 6. Reproduction

[Local algebra](../formal/SwitchLayer.lean) and the
[ordinary addition step](../formal/SwitchStep.lean) prove the
construction. [Decoding](../formal/SwitchRead.lean),
[synchronization](../formal/SwitchOrbits.lean) and
[counting](../formal/SwitchCount.lean) prove the lower bound.
[SwitchPowers](../formal/SwitchPowers.lean) handles every exponent
and the 200-digit count. See the [two-kernel report](../results/switch_codes_lean.json).
The separate [quinary export](../results/quinary_codes_lean.json)
also checks the general lemmas. The finite list of 178 inputs is
checked in Python. The general theorem applies whenever the local
checks succeed.

The first command verifies the catalogue and replays the power-of-two
theorems. The others print examples. In `power:7` the 7 is an exponent.
Digits above base ten are separated by commas.

```sh
python3 -B -I scripts/switch_codes.py --lean
python3 -B -I scripts/switch_codes.py --seed power:1 1
python3 -B -I scripts/switch_codes.py --seed power:7 0011
python3 -B -I scripts/switch_codes.py --seed quinary:3 101
```
