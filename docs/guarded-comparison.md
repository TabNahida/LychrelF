# Memory needed to detect a palindrome within a time limit

**English** · [简体中文](guarded-comparison.zh-CN.md) · [Topic index](topics.md)

Read a **1,000-digit decimal number** once from left to right.
Will it be a palindrome at any of the first **176** additions?
At the middle of the input an exact deterministic algorithm needs
at least **$10^{399}$ distinct states**, or at least **1,326 bits**.
The lower bound holds even if the algorithm knows the length and
time limit. Including the starting value gives the same lower bound.

This finite question has a general answer in **every base**. For a
fixed time limit the maximum possible middle matrix rank is reached
up to a constant factor. Reading opposite digits together gives a
bound independent of the number of digits. The result concerns
finite tests. The [infinite-time construction](lychrel-intersection.md)
applies to a different collection of bases.

## 1. A comparison inside the input

Start with base ten. Choose any two strings $X,Y$ of 399 decimal
digits, allowing leading zeroes. Use the following ordinary digit
string, where a bar complements each digit against 9 and the final
data block is reversed.

```math
\underbrace{99\cdots9}_{100}\ 0\ X\
R(\overline Y)\ \underbrace{00\cdots0}_{101}.
```

The outer digits differ. On the first addition, the zero pair at
depth 100 stops any carry into the leading nines. The result has
100 nines at **each** end and does not grow. Without growth, a
reverse-and-add output is palindromic exactly if all pair sums are
below the base. Indeed, equality of the two outer output digits forces
the next incoming high carry to be zero. It then forces the same
condition one pair further in. In the other direction addition without
carries produces equal opposite digits directly.

The data pairs have sums $X_i+9-Y_i$. Thus there is a hit at step 1
exactly when $X_i\le Y_i$ for all $i$. Section 2 guarantees no hit
from step 2 through step 176, **regardless of the data**.

More generally put $M=b-1$. A fixed prefix $A$ of length $k$, an
arbitrary central padding of $u\ge0$ zeroes and strings of $m$ digits
give this layout, in most-significant-first order.

```math
A\ 0\ X\ 0^u\ R(\overline Y)\ 0^{k+1},
\qquad D=2(k+1+m)+u .
```

Here powers of digits denote repetition, and the complement uses
$M$. Write $H=t+1$ for the number of additions tested. The only
possible hit up to $H$ is at step 1, exactly for the coordinatewise
order, with each of these choices.

| Base | Prefix | Sufficient condition |
|---|---|---|
| $b\ge4$ | $A=M^k$ | $1\le k,\ t\le k$ |
| $b\ge5$ | $A=M^k$ | $4t+6\le6k$ |
| $10$ | $A=9^k$ | $5t+9\le8k$ |
| $10$ | $A=9^k$ | $k\ge100$ and either $t\le175$ or $5t\le8k+66$ |
| Every $b\ge2$ | As in section 3 | $k=82+t$ |

## 2. What can the ends alone guarantee?

In base $b\ge4$ take **any** number whose first and last $k$
digits are all $M$. The ends may overlap. Compare it with the
[reference word](maximal-repdigits.md) of $k+1$ copies of $M$.
Let $g_s$ be the number of digits gained by the reference in $s$
steps. For an integer $r\ge1$ with $2^{r-1}<b$ there is no positive
hit through step $t$ provided

```math
t+(r-1)g_t\le rk .
```

Track $m'$ pairs that match the reference exactly, starting at the
outside. Let $a$ lie between 1 and $r$. At $a<r$ the next pair
has sum at least $2b-1-2^a$, which forces an outgoing carry.
At $a=r$ we need no information about that pair. The invariant
at step $s$ is

```math
rm'+r+s=rk+g_s+a .
```

Initially $(m',a)=(k,r)$. Growth preserves both parameters.
A step without growth increases $a$ by one if $a<r$. At $a=r$
it instead drops one matched pair and resets $a$ to 1.
The [column proof](../formal/GuardStep.lean) bounds the damage
to the first partially known pair in each case. The budget
ensures $m'\ge g_s$ throughout. All disagreement in the reference
can be detected within its first $g_s$ pairs, by the explicit word
formula and the size bound. Thus the input cannot be palindromic
at a positive step in this interval.

Taking $r=1$ gives the first row of the table. For $b\ge5$ the
[width estimate](../formal/MaximumTime.lean) gives $2g_s\le s+3$.
Use $r=3$ or, for decimal, $r=4$. For $k\ge100$ the decimal reference
has gained exactly 75 digits at step 175. Applying the same estimate
from step 175 yields $2g_s\le s-22$ for $s\ge175$. This proves the
sharper row, including the 1,000-digit example.

## 3. A construction for all bases

In decimal, the [exact universal rate](copy-budget.md) improves the padding in the copying argument below to $\lfloor(3t+10)/5\rfloor$ zeros per side for $t$ steps.

There is a useful extension of [copying a finite trajectory](verified/appendix-lift/README.md).
Suppose the two ends of a longer word are both exact copies of a
positive number $x$, in the same left-to-right order. Next to the
copies leave $s$ zeroes on each side of **arbitrary** central data.
After one step, if $s>0$, both ends are copies of $T_b(x)$ and
at least $s-1$ zeroes remain on each side. In fact the nearest
zero pair forces the carry into the high copy to vanish. The low
copy can grow into its first zero. A carry out of the middle affects
at most one zero on its high side. This proves the claim by induction
even when the copies end in zeroes. Any mismatch in the reference is
still visible in the longer word.

In bases two and three take a palindrome $x$ that never hits again.
The [binary](../formal/SetBase2.lean) and [ternary](../formal/SetBase3.lean)
constructions supply such a word by taking both sets empty and using
the output at step one. Its width $w$ is 33 or 82 respectively. Use
$`A=x\,0^{k-w}`$, where $x$ here denotes the entire digit string.
The extra separator in the layout guarantees $k-w$ zeroes around
the data after one addition. The two ends now both equal $x$.
Consequently $t\le k-w$ suffices. In all larger bases a prefix of
maximal digits already works. The uniform choice $k=t+82$ therefore
covers every base.

See [the copy lemma](../formal/GuardCopy.lean), [the first step](../formal/GuardPad.lean),
[the layout](../formal/GuardSplice.lean) and [the uniform theorem](../formal/GuardAll.lean).

## 4. Ordinary order and tensor rank

Make a zero-one tensor indexed by the $D$ input digits. A one
indicates a hit within $H$ additions. Flatten it into a matrix with
the first $\lfloor D/2\rfloor$ digits indexing rows. Choose any
applicable $k$, set $m=\lfloor D/2\rfloor-k-1\ge0$ and use
$u=D\bmod2$. Restrict the rows to the left blocks above and the
columns to the right blocks. The two choices are independent.
Write $Z$ for the hit matrix on this restriction and $J$ for the
all-ones matrix. Over **every field** we get

```math
Z_{XY}=\prod_{i=1}^m [X_i\le Y_i],
\qquad \mathrm{rank}(Z)=b^m,\qquad
\mathrm{rank}(J-Z)=b^m-1 .
```

Indeed, ordering the strings lexicographically makes $Z$ upper
triangular with unit diagonal. Subtracting it from $J$ loses at most
one rank. The zero string gives a zero row of $J-Z$. Equivalently,
the [formal proof](../formal/GuardMatrix.lean) enumerates
[all strings](../formal/GuardOrder.lean) and identifies exactly
which [linear combinations of rows vanish](../formal/GuardKernel.lean).

These are lower bounds on the full matrix ranks, hence on the
intermediate dimension of any exact product of digit matrices.
The full middle rank is at most $b^{\lfloor D/2\rfloor}$. For
fixed $b,H$ the gap is at most a constant factor for large $D$.
In a deterministic one-pass algorithm different rows require
different states after the left block. Otherwise the same continuation
would produce the same answer on two distinct rows. This gives
$b^m$ states for **either** answer convention. The example in section
1 uses $m=399$.

## 5. Allowing random errors

Suppose a randomized one-pass algorithm has at most $S$ states at
the cut and errs with probability at most $\varepsilon<1/2$ on
**each** input. The randomness may be public. Then

```math
\log_2 S\ \ge\ m\lfloor\log_2 b\rfloor\,(1-h_2(\varepsilon)),
\qquad
h_2(p)=-p\log_2 p-(1-p)\log_2(1-p).
```

For $\varepsilon=0$ use section 4. Otherwise encode
$q=m\lfloor\log_2 b\rfloor$ independent uniform bits in $X$,
using the same number of bits in each digit. The state after the
left block can answer a query for any one bit, given the earlier
bits. Set all other digits of $Y$ to $M$. In the queried digit
use the known more significant bits, a zero in the position being
queried, and ones after it. A hit means the bit is zero.

Average over the coins and strings. The expected number of incorrect
bit answers is at most $\varepsilon q$. Fix coins for the first half
and each of the $q$ continuations so the mean over strings is at most
that much. A state and the $q$-bit error pattern now determine the
entire string. Decode from the first bit onwards using the answers
corrected by those error bits.

Give an error pattern with $e$ errors weight
$\varepsilon^e(1-\varepsilon)^{q-e}$. All patterns together weigh
one per state. Thus the total weight used by the $2^q$ strings
is at most $S$. Their geometric mean weight is at least
$2^{-q h_2(\varepsilon)}$ by the bound on the mean error count.
The arithmetic mean is no smaller. This proves the inequality.
At $m=399$, $b=10$ and $\varepsilon=1/3$ the lower bound is
97.79 bits rounded down to two decimals, hence at least 98 whole bits.

## 6. Reading opposite digits together

For the **full** finite test, use one variable per opposite pair,
from the outside in, with an optional last centre digit. At any
cut between these variables the rank over every field is at most

```math
2\,[8(b+1)]^H .
```

Use a chain of $H$ additions. Each addition stores a low carry, a
high carry, a flag for having seen a mismatch, and either no pending
digit or one of $b$ pending high digits. The extra factor two can
record a mismatch in the original input. Start the low carry at zero.
Guess whether this step grows. Initialize the high carry to that
bit and the pending digit to 1 on growth, absent otherwise.

On an incoming pair of sum $q$, the low carry determines the low
digit and its next carry. Guess the incoming high carry $c$, given
the outgoing one $h$. Require $q+c-bh$ to be a digit. On a step
without growth emit that digit opposite the new low digit. On growth
emit the pending digit and store $q+c-bh$ in its place. Compare the
emitted pair and pass it to the next addition.

Close the additions in order. For an even input length require the
carries to meet, passing any pending digit as a single centre.
For an odd input length add the centre digit to itself with the low
carry and require the outgoing bit to equal the stored high carry.
Its output digit is either the new centre or, with a pending digit,
the low member of one final pair. Process that pair normally in
subsequent additions. All closing conditions use only the stored
state and the optional centre.

Every actual input has a unique consistent choice of carries, by
ordinary addition from the low end. Summing paths with the desired
mismatch flags therefore gives the zero-one indicator, even in
positive characteristic. At a cut, group paths by the state they
pass through. Each group contributes a single outer product. This
proves the rank bound. The construction is a matrix product with
unique consistent paths. Deterministic streaming with paired input
is a separate question.

## 7. Verification

[Lean and Nanoda](../results/guard_lean.json) check the digit
construction and the restricted kernels, including the
[decimal instance](../formal/GuardDecimal.lean). The interpretation
as ranks and memory costs, the randomized argument and the upper
bound in section 6 are deductions here. [Ordinary arithmetic](../results/guard.json)
checks 33,520 pairs plus four 1,000-digit examples.

```sh
python3 -B -I scripts/guard.py
python3 -B -I scripts/guard.py --lean
```
