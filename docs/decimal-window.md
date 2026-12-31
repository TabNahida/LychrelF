# How often can a decimal orbit hit a palindrome?

**English** · [简体中文](decimal-window.zh-CN.md) · [Topic index](topics.md)

**Update.** [Checking runs of equality](decimal-frequency.md) lowers the density bound from $1/11$ to $23/254$ and extends the complete test in Section 3 to $23b\le254a$. The original price used for that improvement is described below.

Continue reverse-and-add even after a palindrome. For any positive
decimal input $n$, let $H(n,t)$ count palindromes at steps 1 through
$t$, and let $H_0(n,t)$ include step 0 as well. Several finite
certificates give the following results at **every** input width.

* **Thirteenth visit.** Counting from step 1, the thirteenth visit
  requires at least **106 additions**. Any 105 consecutive terms contain
  at most 12 palindromes. Counting the initial term, the lower bound
  is step 105. Attainability remains open here.
* **Frequency.** For every $t\ge0$,

```math
11H(n,t)\le t+103,\qquad 11H_0(n,t)\le t+104.
```

The upper limiting density is at most $1/11$. The two additive
constants are optimal for this coefficient. The orbit of 10000
visits at times `1, 2, 3, 4, 6, 9, 10, 11, 12, 16, 18` in the first
18 additions. Starting instead at its first output, 10001, gives
11 visits through step 17 when time zero counts. This equality concerns short intervals.

**196.** A direct check of the first 10,000 additions finds no
palindrome. At step 10,000 the 4,159-digit integer has price 25 in
the [checked table](../results/decimal/density.json). Applying the
local bound below from that point gives

```math
11H(196,t)+9975\le t\quad(t\ge10000).
```

The [longer check](decimal-reach.md) rules out the first 100,733,743
steps. Applying the general inequality after this prefix gives
$11H(196,t)\le\max(0,t-100733640)$.

In particular $11H(196,t)<t$ for every positive $t$. This does not
exclude a first palindrome. The question whether 196 is a Lychrel
number remains open.

## 1. How a finite prefix handles arbitrary lengths

Read the input from both ends, padding each stream with zeros after
the **full** digit length. Let $q_j$ be the sum at position $j$.
Thus $1\le q_0\le18$ and $0\le q_j\le18$ thereafter. Take the first
$k$ sums. For each possible carry $e$ into the high block form

```math
L=\sum_{j=0}^{k-1}q_j10^j,\qquad
R=e+\sum_{j=0}^{k-1}q_j10^{k-1-j},\qquad e\in\{0,1\}.
```

Read the low $k$ digits of $L$ from the right and the first $k$
digits of $R$ from the left. A leading carry in $R$ displaces the
innermost high digit. Add corresponding digits to obtain the new
sum prefix $z$. Set $M=1$ if every compared digit is equal, otherwise
$M=0$. For example, for 196 take the full prefix `7,18,7` and $e=0$.
The low stream is `7,8,8` and the high stream `8,8,7`, so the output
887 is already ruled out as a palindrome.

The low calculation is reduction modulo $10^k$. At the high end only
one incoming bit from the remaining columns can affect the result.
This argument does not require the blocks to be disjoint. Beyond the
full input length the actual incoming bit is zero and the high block
is shifted by the extra powers of ten. Thus even a short input follows
one of the two edges and a true palindrome implies $M=1$. For the
formal arithmetic behind this model see the
[earlier prefix proof](verified/appendix-density/README.md).

## 2. A lower bound on visit times

Use one prefix tree for each requested visit count $r$. A leaf gives
a **lower** bound $d_r$ on the number of further additions required
to get that many visits. At an incomplete prefix use the minimum
in its subtree. Set $d_0=0$. Check each leaf against both carries.

```math
\begin{aligned}
M=1&:\quad d_r(q)\le1+d_{r-1}(z),\\
M=0&:\quad d_r(q)\le1+\max\bigl(d_r(z),d_{r-1}(z)\bigr).
\end{aligned}
```

Suppose the actual orbit has at least $r$ visits within some positive
number of steps. Induct on that number. After the first addition it
still needs at least $r-1$ visits. With a mismatch it needs all $r$.
In that case both lower bounds hold, justifying the maximum. This
proof allows a false positive from the prefix test and does not assume
monotonicity of the stored labels. With no steps, a positive visit
count is impossible.

The [checked root minima](../results/decimal/window.json) are
`1, 2, 3, 4, 6, 8, 10, 11, 12, 16, 18, 53, 97`. The first twelve
are [known to be attained](verified/appendix-middle/README.md).
A palindrome at the start of a window can be counted as a virtual
output. Take its own digits as the sum sequence with carry zero.
The two streams agree, the new sums are the real paired sums of the
palindrome, and the inequalities hold for that first edge as well.
Thus the earlier calculation covers any 96 consecutive terms.

The stronger observation is that **every** paired sum of a palindrome is
even. In the [105-term forest](../results/decimal/window_105.json), minimize
$d_{12}$ only over starting leaves whose entire prefixes are even.
At the root this permits `2, 4, ..., 18`, and deeper down also `0`.
As soon as one addition has occurred the restriction disappears.
In fact the readers check both carry options for all nontrivial leaves,
including the ones with odd sums. The unrestricted minimum is still 53.
The even minimum is **105**. The converse of the parity test is unnecessary.

If a window contains thirteen hits, restart at its first hit. The
twelfth *further* hit must be at least 105 positions away, so the window
contains at least 106 terms. If the first hit counts at step 1 or later,
the thirteenth is at step 106 or later. A smaller check illustrates the
same distinction. Nine further hits require at least 15 steps from a
palindrome, attained by 10001 at times `0, 1, 2, 3, 5, 8, 9, 10, 11, 15`
including the starting hit.

## 3. A bound for arbitrarily long segments

For the frequency estimate a single tree assigns prices $P$ from 0
to 103. At an incomplete prefix take the **maximum** below it. Check

```math
11M+P(z)\le1+P(q).
```

Along the real orbit, substituting the full destination can only
decrease the left side. Each actual visit contributes at most $M$.
Sum the inequalities. Intermediate prices cancel and the last is
nonnegative. This gives the bound on any segment of outputs. The
virtual edge for an initial palindrome costs one additional step,
giving the stated bound for $H_0$.

**All linear bounds in this range.** Take nonnegative integers $a,b,c$
with $b\le11a$. Here $b$ is a coefficient. The base is ten.
For all $n,t$, the inequality $bH(n,t)\le at+c$ holds exactly when

```math
4b\le4a+c,\qquad9b\le12a+c,\qquad11b\le18a+c.
```

For $H_0$ the equivalent conditions are

```math
b\le c,\qquad4b\le3a+c,\qquad9b\le11a+c,\qquad11b\le17a+c.
```

Necessity follows from the two examples above. Through step 18
the [small forest](../results/decimal/demo.json) bounds the graph
of the count by the line segments joining $(0,0),(4,4),(12,9),(18,11)$.
Indeed its first eleven root bounds give those inequalities at each
possible visit, and its twelfth is at least 19. A linear functional
is bounded by its maximum on the endpoints of each segment.
For $t\ge18$ and $H>11$, use $11(H-11)\le t-18$ and $b\le11a$.
For fewer visits the last endpoint suffices. For an initial palindrome
apply the same argument with one virtual step, starting at $(1,1)$
on the first segment. For other starts the inclusive conditions imply
the ordinary ones.

## 4. Verification and cost

The [search](../scripts/decimal_density.cpp) uses packed carry
arithmetic. The separate [reader](../scripts/audit_decimal_window.cpp)
uses ordinary integer multiplication and decimal division. It checks
the full branching structure and every required inequality. The new
tables are native certificates. The archived
[weight-seven result](verified/appendix-seventh/README.md) also has
a full Lean and Nanoda replay.

| Certificate | Maximum depth | Leaves | Directed tests |
|---|---:|---:|---:|
| Small forest through step 18 | 2 | 2,826 | 5,268 |
| Earlier bound of 97 | 23 | 5,727,304,386 | 11,408,789,218 |
| 100 consecutive terms | 27 | 9,637,736,022 | 19,204,148,146 |
| [101 consecutive terms](../results/decimal/window_101.json) | 27 | 10,661,462,316 | 21,246,618,258 |
| [102 consecutive terms](../results/decimal/window_102.json) | 27 | 11,834,161,776 | 23,587,234,448 |
| [103 consecutive terms](../results/decimal/window_103.json) | 27 | 13,208,228,928 | 26,328,431,250 |
| [104 consecutive terms](../results/decimal/window_104.json) | 27 | 14,795,363,826 | 29,495,069,694 |
| [105 consecutive terms](../results/decimal/window_105.json) | 29 | 16,622,038,944 | 33,140,960,406 |
| Frequency | 25 | 546,893,730 | 1,093,787,460 |

A preorder byte 255 starts a branch with 18 children at the root
and 19 elsewhere. Other bytes are leaf labels. Visit forests concatenate
the trees in increasing order of $r$. Labels at most one already give
trivial lower bounds, so the reader can skip both tests there.

The [stored frequency proof](../results/decimal/weight11.bin.xz)
keeps the tree and 18,019,792 price hints at possible visits. A zero omits
a hint. Other leaf bytes encode one plus a price. The
[unpacker](../scripts/reduce_decimal_density.cpp) propagates the
implied price caps along edges. Only the expanded tree is trusted
after independent checking. Reproducing the search from the older
tree is optional.

```sh
xmake -j 4 decimal_window decimal_density reduce_decimal_density audit_decimal_window
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --density
```

The first command after the build cross-checks a 2,983-byte forest in
Python and C++ and tests damaged certificates. The next expands the
price table and checks every edge. Allow 12 GiB of RAM. The two
larger searches below are optional. Use a 64-bit machine with tens of
GiB of memory. The earlier thirteenth-visit forest alone takes about 6 GB on
disk and is regenerated locally.

```sh
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --rebuild --keep build/density
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --window --keep build/visits
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_bounds.py --forest build/visits/window.bin
```

For the 100-term bound the [generator](../scripts/decimal_window.cpp)
builds a 10,173,165,801-byte file locally. The [driver](../scripts/decimal_hundred.py)
always runs the CPU audit. The optional [CUDA reader](../scripts/cuda_window.cu)
expands the tree by depth and propagates carry bits on the GPU. The two
audits produced identical per-tree totals, minima and depths. The file
digest identifies the run. A digest alone cannot replace either audit.

The first command below runs small controls, including the 15-step
example. The second regenerates and checks the full certificate. The
last two commands require a CUDA installation and a compatible GPU.

```sh
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --generate build/hundred.bin
xmake -b cuda_window
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --cuda --forest build/hundred.bin
```

Starting from the [earlier 100-term report](../results/decimal/hundred.json), reuse the previous labels as initial guesses and refine the trees. The 105-term forest has 923,446,608 branches and occupies 17,545,485,552 bytes. Each audit starts from scratch, independently of the previous conclusion. Both CPU and CUDA readers checked spans 101 through 103. The independent CPU reader checked spans 104 and 105. To repeat all extensions on the CPU, omit `--cuda` from the first three commands.

```sh
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 101 --previous build/hundred.bin --generate build/window_101.bin --cuda
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 102 --previous build/window_101.bin --generate build/window_102.bin --cuda
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 103 --previous build/window_102.bin --generate build/window_103.bin --cuda
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 104 --previous build/window_103.bin --generate build/window_104.bin
OMP_NUM_THREADS=4 python3 -B -I scripts/decimal_hundred.py --span 105 --previous build/window_104.bin --generate build/window_105.bin
```
