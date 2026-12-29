# Six-step windows characterize a complete decimal orbit

**English** · [简体中文](decimal-panel.zh-CN.md) · [Topic index](topics.md)

A decimal integer adds its reversal, and every later integer does the same. Can we recognize the entire trajectory from local carry records, with no future digits supplied? **Yes.** Five consecutive records determine the incoming sum of one opposite pair. Six suffice to check that all the five-step answers fit together. Both bounds are sharp, even when the individual windows occur in real integers.

The [whole-orbit theorem](../formal/DecimalPanel.lean) includes the outer boundary, the first row and every new digit. It applies to every growth pattern. Its infinite hypothesis still requires a consistent assignment at arbitrarily late times. No such assignment avoiding palindromes forever has been constructed here for 196 or for any other decimal start.

## 1. Which records are given

Use [the two cut equations](decimal-strip.md). At time $t$ write $d=10$ if the length grows and $d=1$ otherwise. At cut $j$ add the first $j$ digits of the input to the reversal of its last $j$ digits. Subtract $d$ times the first $j$ output digits. The result is $a$. Let $c$ be the incoming carry after adding the opposing low block. A cut has $-1\le a<d$ and $c\in\{0,1\}$. Lean stores $a+1$.

One record consists of $d$ and the two cuts $(a,c),(b,e)$ at $j,j+1$. With input pair sum $q$, output digits $h,l$ and next pair sum $q'$, a legal step means

```math
q+10a=dh+b,\qquad q+c=l+10e,\qquad q'=h+l,
\qquad 0\le q\le18,\quad 0\le h,l\le9.
```

All variables here are integers. The column stays at the same depth as the input grows. For this test, record both sides of **every** column across the full width, including columns past the middle. The [nine-step reconstruction](decimal-strip.md) uses a sparser grid with a cut only every other column.

## 2. A sharp overlap test

Subtract two candidate solutions for the same records. Then $d\Delta q'=(d+1)\Delta q$. Run the bound backwards. On an ordinary step the bound halves, rounded down. On growth, any nonzero difference must have $|\Delta q|=10$ and $|\Delta q'|=11$ because both sums lie between 0 and 18. The successive bounds are

```math
18\ \longrightarrow\ 10\ \longrightarrow\ 5\
\longrightarrow\ 2\ \longrightarrow\ 1\ \longrightarrow\ 0.
```

Thus a five-step window, if feasible, gives a unique starting sum. If every consecutive six-step window has a solution, its first five steps and last five steps give the unique answers at neighboring times. Its first transition therefore links those two answers. This proves [the infinite column test](../formal/PanelFive.lean) without a periodicity assumption.

Here is a [sharp example](../formal/PanelSharp.lean) at depth 2, counting from zero. Use the first record from 10009, then all records from 101010. At the four overlapping ordinary steps both cuts are $(0,0)$ on both trajectories.

| Start | Five growth bits | Pair sums, including the end |
|---:|---|---|
| 10009 | `10000` | 0, 0, 0, 0, 0, 0 |
| 101010 | `00001` | 1, 2, 4, 8, 16, 14 |

The first window forces 0 at time one. The second forces 1 there. Every five-step window occurs in an actual orbit, yet the first six records cannot belong to any one column. The two four-step answers also show why five are needed for uniqueness.

## 3. Restoring an integer from the columns

Write $w_t$ for the input width, $\epsilon_t$ for the growth bit and $Q(t,j)$ for the five-step answer. The [chart conditions](../formal/PanelLayer.lean) for a prescribed positive integer $x$ are as follows.

1. Begin with the width and all opposite sums of $x$. Require $w_{t+1}=w_t+\epsilon_t$.
2. Each position $0\le j<w_t$ passes the six-step test starting at $t$. Adjacent positions share their common cut.
3. The cuts at positions 0 and $w_t$ are $(0,0)$ and $(\epsilon_t(Q(t,0)\bmod 10),\epsilon_t)$.
4. On growth the new last position satisfies $Q(t+1,w_t)=Q(t+1,0)$.

To prove sufficiency, assume the current sums are correct. From the low end, division by ten determines every low digit and carry. The terminal carry fixes growth. At the other end the terminal high offset is zero on an ordinary step, or the units digit on growth. Work back towards position zero. Knowing the next high offset determines the preceding one on an ordinary step because the digit is in $[0,9]$. On growth the two candidate offsets can differ by at most nine, while the preceding column makes their difference divisible by ten. The outer cut handles position zero.

Thus [both digits are correct](../formal/PanelRestore.lean). The new position, when present, is fixed by reflection. Induction [recovers every row](../formal/PanelOrbit.lean), and the real orbit supplies the converse. This argument prevents two separately plausible half-rows from disagreeing at the middle.

## 4. Testing for a palindrome

Call a cut aligned if it is $(0,0)$ or, on growth only, $(1,1)$. Starting at an aligned cut, the next cut is aligned exactly when $h=l$. Thus the output is a palindrome if and only if all cuts in the row are aligned. Even on growth the untested last comparison repeats the outermost one. See [the propagation proof](../formal/SignalMirror.lean).

**A positive start is Lychrel in the positive-step convention exactly when there exists such a chart with an unaligned cut in every row.** Its depth may change. The strict convention also requires the start itself to be nonpalindromic. These are `positive_steps` and `strict_steps` in [DecimalPanel](../formal/DecimalPanel.lean). The rows have unbounded width. The window bound alone gives no finite stopping rule for an infinite orbit.

For the 53-step pattern, a [separate arithmetic test](decimal-projection.md) compresses a block of 53 column equations into one integer and a modulo-eight path. The [replay report](../results/decimal_signal_lean.json) covers both methods.
