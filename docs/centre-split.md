# When must the central digits stop agreeing?

**English** · [简体中文](centre-split.zh-CN.md) · [Topic index](topics.md)

In every base $b=2^k+1$, **every positive trajectory has infinitely
many terms whose central digits disagree**. Continue adding after any
palindrome. For even lengths compare the middle two digits. For odd
lengths of at least three compare the middle three. A disagreement in
the latter test can occur inside a palindrome, as in `121`.

This gives a limit on how long a single repeated digit can occupy the
centre. There is no claim of infinite palindrome avoidance. For base
seven, outside this series, a [separate argument](seven-window.md)
controls four digits at a prescribed depth.

## 1. A finite bound in every base

Let $D_t$ be the width after $t$ steps, with $D_0\ge2$. Write $d_t$
for the digit at position $\lfloor D_t/2\rfloor$ counted from the
right starting at zero. Call a centre **flat** if all digits in its
central pair or triple equal $d_t$. Different times can have different
digits. Suppose $b\le2^k+1$ and $(b-1)\mid2^r d_0$ for nonnegative
integers $k,r$. If the centre is flat from time 0 through $N$, then

```math
D_N\le 2(D_0+r)-2,\qquad
N<(k+2)(D_0+2r-1).
```

For $b=2^k+1$ take $r=k$ regardless of the initial digit.
Apply the time bound at any later starting point. A positive one-digit
start eventually grows, so the recurring conclusion follows. In
decimal this particular divisibility test applies only to 0 and 9.

The width bound at $r=0$ is sharp in every base. Start with $D\ge2$
copies of $b-1$. The first disagreement occurs at width **$2D-1$**.
For example, `999 → 1998 → 10989` first disagrees in the middle
triple `098`. See the [exact word formula](maximal-repdigits.md).

## 2. Why the centre changes

**Overlapping columns.** Consecutive widths differ by zero or one.
In two adjacent columns at the overlap of the old and new centres,
the input pair sums both equal $2d_t$ and the output digits both
equal $d_{t+1}$. Subtracting the column equations shows that the
three carries agree. Thus

```math
d_{t+1}=2d_t-(b-1)c,\qquad c\in\{0,1\}.
```

After $r$ steps the digit must be 0 or $b-1$. Each of these two
extremes persists while the centre stays flat.

**A moving boundary.** Fix that extreme $e$. Read pairs from the
ends inwards and take the last depth $j$ before the centre whose
sum differs from $2e$. The next pair has sum $2e$. At an extreme
that forces both digits individually. Applying the low and high
column equations at these two depths shows that the next word has a
differing pair at depth $j+1$ if it grows, or at $j$ or $j+1$
otherwise. The remaining width $D_t-2j$ decreases by at least the
width gain. A flat centre requires at least four positions left.
If the outside pair also equals the extreme, the extreme is maximal
and its low digit changes at the next step. Accounting for this
one possible delay gives the stated width bound.

**The time bound.** Let $s$ be the outer digit sum. A step without
growth at least doubles $s$. Its score $\lfloor\log_2 s\rfloor$
increases by at least one then, and lies between 0 and $k+1$.
Telescoping gives $N<(k+2)(D_N-D_0+1)$. Substitution finishes the proof.

## 3. Verification

Follow [the column equations](../formal/MiddleDigits.lean),
[the central recurrence](../formal/MiddleFlat.lean),
[the boundary proof](../formal/MiddleDefect.lean),
[the time estimate](../formal/MiddleGrowth.lean) and
[the final theorems](../formal/MiddleBound.lean).
The [joint replay](../results/middle_lean.json) with maximal repdigits
checks 4,746 declarations in Lean and Nanoda.

```sh
python3 -B -I scripts/middle.py
python3 -B -I scripts/middle.py --lean
```
