# How common can a four-step return be?

**English** · [简体中文](neutral-sieve.zh-CN.md) · [Topic index](topics.md)

## 1. A bound over all bases

Let $A$ be the set of integer bases $b\ge2$ admitting a
[paired return](paired-short.md) after four additions. The two
growing blocks have the same width. All finite ends and gaps are
allowed, and the return may start after a transient. Write $A(X)$
for the number of such bases at most $X$.

**Theorem with finite computations.**

```math
\limsup_{X\to\infty}\frac{A(X)}{X}
\le\frac{596042189}{7549747200}<0.079.
```

This bounds the upper natural density of bases supporting this
particular four-step mechanism. It gives no upper bound for the
density of bases with Lychrel numbers in general. The computation
covers infinitely many bases by rejecting whole arithmetic
progressions. A surviving progression may contain no examples.

The [finite census](../results/paired_short.json) and this proof answer
different questions. Through base 100,001 there are 160 examples of
bases including binary. The sieve below applies at **every**
$b\ge100002$. Changing finitely many bases does not affect the bound.

## 2. Two alternatives

In this range the [short-period reduction](paired-short.md) forces
growth two and the overflow schedule `0101`. Put $n=b-1$. In the
**equal-digit** case write the common digit divided by $n$ in lowest
terms as $j/m$. The [single-run tests](period-four.md) give
$`m\in\{5,15\}`$ and $m^2\mid n$. Indeed $m$ is a nontrivial divisor
of 15, and $m=3$ is excluded by the [alternating-digit obstruction](one-run-alternating-obstruction.md).
The digit-sum condition requires $m$ to divide twice the digit,
whence $m^2\mid n$. Rotation by two additions multiplies $j$ by
four modulo $m$. Test $j=1,2$ at denominator 5 and $j=1,2,7,11$
at denominator 15.

In the **neutral** case orient time so that the last overflow is
a low shift at the center. Complement the center if necessary to
normalize the last low carry to zero. This leaves a word of the form
$\lambda\mu\nu0$. The exterior must still be checked in both orientations
of the digits. The following implications hold already for $b\ge17$.

```math
\begin{aligned}
&(\lambda,\mu,\nu)=(1,1,0),\quad b\equiv3\pmod8,\\
&\qquad\text{or}\\
&(\lambda,\mu,\nu)=(1,0,1),\quad b\equiv2\pmod4.\\[2pt]
&b\equiv26\pmod{128}\quad\Longrightarrow\quad b=26.
\end{aligned}
```

The last line applies to neutral returns only. It singles out the
known base-26 example in a whole progression. There is no corresponding
claim about longer returns there.

The [Lean statements](../formal/NeutralResidues.lean) start from the
[explicit cut equations](../formal/NeutralFour.lean). They exclude
finite paths of **every** length by giving sets of labels closed
under the next step and disjoint from terminal labels. The exterior
test is relaxed to equality of the two ordinary high bits and the
first ordinary low bit. This includes the complemented endpoint. For
the last implication, split the progression above 26 into
$154+256t$ and $282+256t$ for nonnegative $t$. The two proofs give
closed sets separately. Both kernels [checked 4,810 declarations](../results/neutral_residues.json).
The reduction to these equations and the larger sieve are separate
parts of the argument.

## 3. The two finite graph tests

Use the [column convention](paired-periods.md). At the center, list
the four entries starting at L, then O, H, O. Write the coefficients
as $(-a,d),(-i,f),(u,v),(-j,z)$. The six entries $a,i,j,f,v,z$ are
bits. Initially the ordered pairs are

```math
(-1,1-b),\quad(\lambda-1,\lambda),\quad(b\mu-1,\mu),\quad(\nu-1,\nu).
```

An empty or single-digit gap would require

```math
i=f,\qquad 0\le s=u+v<b,\qquad 2(2s-bj+z)-ba+d=0.
```

These necessary equations even omit a digit check. To remove one more
pair let $e_0,e_1,e_2,e_3$ be the high bits and $C,c_1,c_2,c_3$ the low
bits to try. Write $q$ for the sum entering L and $y_0,y_2$ for the
high digits out of L and H. Direct substitution gives

```math
\begin{aligned}
q&=bC-d,& y_0&=q-ba+e_0,&y_2&=u+e_2,\\
J_1&=f+e_1-b(i+c_1),&J_2&=y_2+v-bc_2,&J_3&=z+e_3-b(j+c_3),\\
q_1&=x_0+y_0,&q_2&=2q_1+J_1,&q_3&=q_2+J_2,\\
q&=2q_3+J_3,&4x_0&=q-4y_0-2(J_1+J_2)-J_3.
\end{aligned}
```

Check all output digits. The new bits are $e_0,e_1,e_3,c_1,c_2,c_3$
in the order used above, and the new offsets are $C-x_0,q_2-be_2$.
The first program solves backwards for $q_3,q_2,q_1$ in quarter units.
The audit solves directly for $x_0$ and runs the four columns forwards.

For the exterior start at the stable cut and move **outwards** in two
groups O,H. For a neutral bit $c$ the inner coefficients are
$(b^\delta c-1,c)$ at a step with overflow $\delta$. For equal digits use
the coefficients from the [one-run reduction](paired-short.md).
Write the inner O,H entries as $(-H,C),(Z,D)$. Guess the outer high
overflow bit $e$ and outer ordinary bits $h,l$. Then the two O output
digits have sum $S=Z+be$ and difference $l-H+b(h-C)$, low minus high.
The O input sum $Q$ therefore satisfies

```math
2Q=S+b(C+h)-H-l.
```

Try each incoming low bit $w$ at H. Its low output is $S-bD+w$.
Subtract that digit from the **other** group's $Q$ to get the high
digit. Subtract $e$ from the high digit to get the outer offset.
This reconstructs both groups. At the root all coefficients must
vanish, or after complementation all six bits must be one and both
high offsets $b-2$. Allowing both tests even for equal digits and
ignoring the leading-digit test can only enlarge the candidate set.

## 4. Excluding an infinite progression at a time

Write $b=B+Mt$ with $t$ a nonnegative integer. Take the least allowed
$B\ge100002$. In the neutral case $M=2^k$. In the other case impose
$b\equiv1\pmod{m^2}$ as well, so $M=2^k m^2$. All cut coordinates start
as integral affine functions of $t$.

1. Keep an inequality if it might hold somewhere on the progression.
   For example $x+st\ge0$ is possible if $x\ge0$ or $s>0$. Different
   tests may use different $t$. This deliberately retains extra paths.
2. An exact division by $D$ is impossible if $\gcd(s,D)$ does not divide
   $x$. When only some parameter values work, keep the class for
   further splitting. When all work, divide both coefficients.
3. A class is excluded only if there is no possible terminal and every
   successor remains in an exhausted set of cut labels. Repeated labels
   use exact equality. Reaching a resource limit keeps the class.
   The center producer can pass unresolved labels to the two finer
   progressions. Restricting the parameter preserves every earlier
   impossibility.

The [independent audit](../scripts/audit_neutral_sieve.cpp) starts
again at the original cut for **each deletion**. It uses values at
$B,B+M$, checks the two or four possible remainders directly and uses
the alternative column calculations above. It also checks that no
previously discarded class reappears. In all, the center audit
rechecked **1,596,108 deletions** and **294,386,017 cut labels**.

## 5. Counting the union

The neutral center leaves 20,491,180 residues modulo $2^{28}$.
The exterior tests use $2^{18}$, leaving 86,807, 78,238 and 78,728
residues for the neutral, fifths and fifteenths cases respectively.
Intersecting the two neutral masks leaves 17,954,496 residues modulo
$2^{28}$.

Pair each such dyadic coordinate with a residue modulo 225. By the
Chinese remainder theorem every pair occurs exactly once per block
of $225\cdot 2^{28}$ bases. For the neutral case keep all 225 choices.
For fifths keep the nine choices congruent to one modulo 25. For
fifteenths keep just one modulo 225. The latter choice is already
included whenever fifths survive. Counting the union gives

```math
\frac{4039761600+779040768-50464856}{60397977600}
=\frac{4768337512}{60397977600}.
```

The [report](../results/neutral_sieve.json) lists every level. The
[compressed masks](../results/neutral_sieve.bin.xz) store center bits
in increasing residue order, least significant bit first, beginning
at exponent four. Each exterior table then has one byte per residue
beginning at exponent one, one bit per numerator in the order in
Section 2. The neutral mask uses bit zero. The first command only
recounts. The second group rechecks the negative classes, the third
also [regenerates the masks](../scripts/neutral_sieve.cpp), and the
last replays the two Lean implications.

```sh
python3 -B -I scripts/neutral_sieve.py --counts

xmake -j 2 audit_neutral_sieve
OMP_NUM_THREADS=4 python3 -B -I scripts/neutral_sieve.py

xmake -j 2 neutral_sieve
OMP_NUM_THREADS=4 python3 -B -I scripts/neutral_sieve.py --generate

python3 -B -I scripts/neutral_residues.py
```
