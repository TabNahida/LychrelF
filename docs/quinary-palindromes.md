# Palindromic Lychrel numbers in base five

**English** · [简体中文](quinary-palindromes.zh-CN.md) · [Topics](topics.md)

**★ Tab Ye · LychrelF.** From **1,729 digits onward**, at every length there is a base-five
palindrome that never produces another palindrome under reverse-and-add.
The number of such starting values grows at least exponentially in the length.
The same calculation leads to a [memory lower bound](#3-two-sets-in-one-integer)
for testing Lychrel membership.

These examples separate the [two conventions](positive-steps.md).
Write $L_0$ for avoidance from time zero and $L_1$ for avoidance from time one.
The difference $L_1\setminus L_0$ counts precisely the starting values studied here.
For comparison, [strict examples](quinary.md) exist at every length from 1,595 digits.

## 1. Four examples

Use the [three digit strings](../results/quinary_palindromes.txt) as written, most significant digit first.
A fourth example is obtained by changing only the central digit of line 1 from `2` to `1`.
Let $T$ be reverse-and-add in base five and let $V_{i,t}(k)$ denote phase $t$ of
family $i$ in the [digit file](../results/quinary_digits.txt) with $k$ complementary pairs inserted as in
[the proof of the 22-step return](quinary.md). Line numbers start at 1 and phases at 0.

| Palindrome line | Digits | Family $i$ | Cut from either end | One repeatable block |
|---:|---:|---:|---:|---|
| 1 | 1,619 | 1 | 623 | `14034130` |
| 2 | 1,706 | 2 | 623 | `14034130` |
| 3 | 2,542 | 5 | 1,197 | `04211301` |

Each starting palindrome $P$ satisfies

```math
T^{14}(P)=V_{i,9}(0),\qquad T^t(P)\ne R_5(T^t(P))\quad(t\ge1).
```

Here $R_5$ reverses the digits without padding. The first 13 additions avoid
palindromes. From the 14th addition on, the 22-step return proves avoidance forever.
[Lean](../formal/QuinaryPalindromes.lean) checks all four starting values, the
ordinary reversals, the joining times and the two membership answers.

For any of the three printed lines, insert $r$ copies of the indicated block at the left cut
and the reverse of that entire insertion at the right cut. The resulting palindrome joins
$V_{i,9}(8r)$ at step 14. The next section explains the digit test for repeating a block.

## 2. Counting palindromic starting values

The two shorter lines have the same boundary conditions. Write $C_n$ for the
number of closed walks of length $n$ at their common boundary in the graph below.
The [integer certificate](../results/quinary_palindrome_graph.json) gives

```math
C_n>0\quad(n\ge12),\qquad
C_{76+j}\ge 92553411813999965249982551
\left(\frac{2543}{1000}\right)^j \quad(j\ge0).
```

Each walk gives a **different palindrome** of length $1619+2n$ on line 1 and
$1706+2n$ on line 2. This covers odd lengths from 1,643 and even lengths from 1,730.
In particular, for all sufficiently large $D$, the difference has
$\Omega(2.543^{D/2})$ words of that length. For the same line and $n$, they all
merge after 14 additions. [Counting disjoint trajectories](quinary-orbits.md) is a separate problem.

**Rank for the difference of the two languages.** For either line and a fixed
$n$, take the left halves of those $C_n$ palindromes as rows and the matching
right halves as columns. Put the common center digit on the left for odd widths.
Let $A_0,A_1$ record membership under the two conventions. The diagonal
consists of the proved examples. Every off-diagonal word is nonpalindromic
at time zero, so the answers on it agree. Over any field,
$A_1-A_0=I$ on this restriction. The rank of the difference and the sum
of the two full ranks are therefore at least $C_n$. This gives a bound on
the sum without identifying which matrix has the larger rank. The separate
[intersection argument](lychrel-intersection.md) bounds each rank individually.

### The boundary equations

Place a cut at distance $p$ from either end of each of the first
14 words, starting at time zero. Let $H_t,L_t$ be those outer words and let $g_t$ be the
length increase in step $t$ to $t+1$. Brackets denote numeric value. Reversing a fixed-width
word keeps all positions, including zeros. The boundary of the insertion has two coordinates per step.

```math
a_t=[H_t]+[L_t^{\mathrm{rev}}]-5^{g_t}[H_{t+1}],\qquad
c_t=\frac{[L_t]+[H_t^{\mathrm{rev}}]-[L_{t+1}]}{5^p},
\qquad 0\le t<13 .
```

The numbers $a_t$ lie between $-1$ and $5^{g_t}-1$ and $c_t$ is 0 or 1.
For all three examples the growth string is `0011100100101`.
A graph vertex records the 13 pairs $(a_t,c_t)$. An edge inserts one symmetric pair of
digits $d,d$ at time zero and changes the boundary from $(a,c)$ to $(a',c')$.
Start with $q_0=2d$. For $t=0,\ldots,12$, ordinary addition forces the next high
and low digits $u,v$ of this column.

```math
5^{g_t}u=q_t+5a_t-a'_t,\qquad v=q_t+c_t-5c'_t,\qquad q_{t+1}=u+v .
```

Both digits must be integers in $[0,4]$. Require $q_{13}=4$.
A closed walk restores the original boundary at the centre, so the unchanged middle
satisfies all 13 additions. At times 1 through 13 an outer mismatch remains.
At time 13 the opposite sums are those of phase 8 with $n$ extra pairs of sum 4.
One more addition gives exactly phase 9 with parameter $n$.

**Why there is no double counting.** Fix the starting digits of a closed walk.
At each step the low digits are forced from outside in by $c_t$.
Number the inserted pairs from $j=0$ on the outside. Sum the high equations
with weights $5^{n-1-j}$. The intermediate corrections cancel and the two endpoint
corrections are fixed. This determines the value of the entire new high word.
Its digits determine every intermediate $a_t$ by the same equations. Iterating this
argument over time recovers every vertex of the walk.

**Finite verification.** There are 342,868 vertices and 678,695 labelled arcs in the
retained graph. With $A$ its adjacency matrix and $e$ the unit row at the common boundary,
set $x=eA^{76}$. The programs check $1000xA\ge2543x$ componentwise by exact integer arithmetic.
Multiplying on the right by $A^j$ preserves the inequality. The root coordinate proves
the bound above, together with the direct counts through 76. Any verified subgraph
suffices for this lower bound.

## 3. Two sets in one integer

Take the first half of line 2 and split its 853 digits into $A$ of length 623 and
$B$ of length 230. Set $`P=A\,\mathtt{2002402}`$ and $`Q=\mathtt{04424130}\,B`$.
Encode two sets by their length-$m$ bit strings $x,y$. Use the blocks

```math
H_0=\mathtt{000402},\quad H_1=\mathtt{030402},\qquad
B_0=\mathtt{000000},\quad B_1=\mathtt{030000}.
```

The following integer has $1736+12m$ digits. Each half depends on just one of the two sets.

```math
N(x,y)=P\,H_{x_1}\cdots H_{x_m}\,Q\,0^{238}
(B_{y_1}\cdots B_{y_m})^{\mathrm{rev}}\,0^{630}.
```

On the first addition the three disjoint bit pairs produce matching halves.
The pair `11` adds `3` to `3` in base five. The carry runs in opposite directions
in the two halves and breaks the symmetry. The block boundaries absorb the carry.
The mismatch matters for exactly one test. All further tests are safe,
and **every** pair of sets arrives at the same point at step 15.

```math
N(x,y)\in L_0\iff N(x,y)\in L_1\iff \exists i,\ x_i=y_i=1,
\qquad T^{15}(N(x,y))=V_{2,9}(15+6m).
```

Thus $3^m$ inputs have their only palindrome at step 1 and $4^m-3^m$ inputs never reach one.
These counts concern the inputs $N$, not the palindromes reached one step later.

The [twelve templates](../results/quinary_sets.json) use the first two printed palindromes
and six choices of the digits before $B$. With the odd-length palindrome, halve its
centre digit to obtain the centre of $N$. This explains the choice of `2` on line 1.
Every $D\ge1745$ admits at least $\lfloor(D-1745)/12\rfloor$ independent bit pairs.
A deterministic machine reading the digits from left to right needs at least

```math
2^{\lfloor(D-1745)/12\rfloor}
```

states to decide either convention, even when it knows $D$ in advance.
Two different left halves can be distinguished by a singleton on the right.
[Lean](../formal/SetBase5.lean) also proves nonregularity of the difference by
a separate diagonal restriction. See [the general argument](lychrel-intersection.md)
for the communication and rank consequences.

## 4. Reproduction

The [C++ search](../scripts/quinary_palindromes.cpp) finds the printed examples
and reconstructs the graph. [Python](../scripts/quinary_palindromes.py) checks each
arc and the integer inequality independently. The graph count is a computer-assisted
result. The two Lean replays separately cover [the four palindromes](../results/quinary_palindromes_lean.json)
and [the set encodings at all widths](../results/quinary_sets_lean.json).

```sh
xmake -b quinary_palindromes
python3 -B -I scripts/quinary_palindromes.py --search
python3 -B -I scripts/quinary_sets.py --bits 1010 0101
python3 -B -I scripts/quinary_palindromes.py --lean
python3 -B -I scripts/quinary_sets.py --lean
```
