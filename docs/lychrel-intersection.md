# Can a finite automaton recognize Lychrel numbers?

**English** · [简体中文](lychrel-intersection.zh-CN.md) · [Topic index](topics.md)

**No in bases 3, 5, 6, 9, 11, 13 and every positive power of two.** Read the
canonical digits of a positive integer from the most significant end.
In each of these bases the answer holds for both [starting conventions](positive-steps.md).
Even the set on which the conventions disagree is nonregular.

This is a result about avoiding palindromes **forever**. It gives a
lower bound on memory for a particular model of computation. It leaves
decidability by a general algorithm open. No decimal case is inferred.

## 1. A pair of sets hidden in the digits

Let $T_b$ be reverse-and-add. Write $L_0$ for no palindrome at any time
from 0 onward, and $L_1$ for no palindrome from 1 onward. For any $m\ge0$,
encode two subsets of an $m$-element set by their bit strings $x,y$.
The first half of the input depends only on $x$, the second only on $y$.
The resulting integer $N(x,y)$ satisfies

```math
L_0(N(x,y))\iff L_1(N(x,y))\iff \exists i,\quad x_i=y_i=1.
```

For fixed $b,m$ **all these inputs reach the same number** after $d$
additions. Each starts with unequal outer digits. If the sets are
disjoint, the only palindrome occurs at time 1. All other pairs avoid
palindromes forever. Thus $3^m$ inputs visit once and $4^m-3^m$ never
visit. These are counts of starts, all in a single eventual trajectory.

| Base | Input digits | $d$ | Target parameter $k$ | Proof |
|---|---:|---:|---:|---|
| 2 | $33+18m$ | 10 | $16+9m$ | [binary](../formal/SetBase2.lean) |
| 3 | $82+14m$ | 10 | $1+7m$ | [ternary](../formal/SetBase3.lean) |
| 4 | $27+16m$ | 10 | $12+8m$ | [base 4](../formal/SetBase4.lean) |
| 5 | $1736+12m$ | 15 | $15+6m$ | [base 5](../formal/SetBase5.lean) |
| 6 | $137+20m$ | 10 | $10m$ | [base 6](../formal/SetBase6.lean) |
| 8 | $61+16m$ | 9 | $29+8m$ | [base 8](../formal/SetBase8.lean) |
| 9 | $130+20m$ | 9 | $17+10m$ | [base 9](../formal/SetBase9.lean) |
| 11 | $66+12m$ | 6 | $6+6m$ | [base 11](../formal/SetBase11.lean) |
| 13 | $121+12m$ | 10 | $6m$ | [base 13](../formal/SetBase13.lean) |
| $2^r$, $r\ge4$ | $22+16m$ | $r+4$ | $9+8m$ | [all exponents](../formal/SetPowers.lean) |

See the [base-five construction](quinary-palindromes.md#3-two-sets-in-one-integer) and the [other digit tables](../results/intersection.json). In
each row take the fixed prefix $P$, the high blocks $H_0,H_1$, the
low blocks $B_0,B_1$ and the core $C$. The low blocks are listed
**outside in**. Concatenate as follows, reversing the whole low string.

```math
P\ H_{x_1}\cdots H_{x_m}\ C\
(B_{y_1}\cdots B_{y_m})^{\mathrm{rev}}\ 0^{|P|}.
```

For example, use the following data in base three. The final `0^34` denotes 34 zeros.

```text
P   1010211
H0  0110211    H1  0200211
B0  0010000    B1  0100000
C   0220212120211221101000122000000201 0^34
```

Here are both sides of a block after the first addition, each read from
the outside. The carry going to adjacent blocks is independent of the bits.

| Bits | High | Low |
|---|---|---|
| 00 | `0120211` | `0120211` |
| 01 or 10 | `0210211` | `0210211` |
| 11 | `1000211` | `0010211` |

The outer ends now mirror each other and the core is symmetric. Only
the last row spoils the palindrome. Try these two 110-digit starts.
Both reach [the ternary word](ternary-lychrel.md) $W(15)$ at time 10.
Their visit lists are respectively `[1]` and `[]`.

```sh
python3 -B -I scripts/intersection.py --base 3 --bits 10 01
python3 -B -I scripts/intersection.py --base 3 --bits 10 11
```

## 2. Why later additions cannot change the answer

For each step we record the two ends, the four pairs of blocks and
the core. A local check proves the step simultaneously for every
number and order of blocks. Here is the invariant behind
[the induction](../formal/Intersection.lean). Let $X$ be the interior
before an addition and $Y$ the proposed next interior. Use $[X]$ for
the value of a digit word, preserving its width for reversal. Each
step has fixed coefficients $a,u,v,f$ satisfying

```math
b^{|X|}a=b^{|Y|},\qquad
[X]+[X^{\mathrm{rev}}]+u b^{|X|}+v=[Y]+f b^{|X|}.
```

First check this on the core. The two identities in `Tile` ensure that
wrapping either side with any matching pair of blocks preserves it.
The two outer identities in `Edge` cancel the remaining terms. This
proves ordinary integer addition, including length increases. A fixed
mismatch in the ends excludes palindromes from time 2 to arrival.

For a power of two, write $F=b-1$. At arrival the word is
$`1\,0\,F^{k+1}\,(b-2)\,F\,0^{k+2}`$, with superscripts denoting
repetition. The [power-of-two proof](../formal/PowerBases.lean) excludes
every subsequent palindrome. For the uniform construction put $b=16a$
with $a=2^j$. The [affine identities](../formal/AffineRows.lean) use
digits of the form $u a+v t+w$. Between the first test and the fixed
final phases, the parameter $t$ doubles through the powers of two below
$a$. The case $a=1$ skips that loop. The proof checks the entire range
of parameters symbolically.

In bases 3, 6, 9 and 11, the target has two growing runs. The respective
periods are 20, 12, 10 and 6. The run lengths increase by 6, 3, 2 and 1.
Each phase has a mismatch in the outer ends. The [run proof](../formal/SetRuns.lean)
checks these returns, including a 123-digit core in base six. The
[generator](../scripts/intersection.py) contains the exact target at
each parameter. The Lean statements cover arbitrary bit lengths.

### A carry across blocks in base thirteen

For the first base-13 row, use the following words, with A, B, C denoting
10, 11, 12. The fifth addition leaves two possible block types on either
side. In the usual high-to-low order they are `4AAAA4` for equal bits
and `AA44AA` for different bits.

```text
P   2CAA6703C2CC208327A85853262C3AC32C1A688367619C6A140483840483
H0  740473    H1  6B6B63
B0  100010    B1  076700
C   4
```

At step 6 a block depends on whether the **preceding** bits differed.
Write this bit as $s$, initially zero. Use the coefficients
$(a,u,v,f)=(13,8-s,s,0)$ on entering the block, and replace $s$
by the exclusive-or of its two input bits on leaving. By step 7
all four blocks have become six copies of 4 on both sides.
[The carry induction](../formal/IntersectionCarry.lean) and
[its application](../formal/SetThirteen.lean) check the two steps together.
At time 10 the result is phase 4 of the [AX family](base13-one-run.md)
with no loop and initial middle length $13+12m$. Twenty further
steps add six eights to the middle.

Varying only the [core](../scripts/intersection13.py) covers all twelve
width residues. If the width is $D\ge141$, at least
$2^{\lfloor(D-141)/12\rfloor}$ states are required at that width.
The threshold is sufficient. It need not be minimal.

```sh
python3 -B -I scripts/intersection.py --base 13 --width 168 --bits 10 11
```

### Every sufficiently large width

Each base in the first table also admits a construction for **every**
input width $D$ from a threshold on.
The table bounds the number of independent pairs $m$ from below.
The state bound at that width is $2^m$.

| Base | Threshold | Lower bound for $m$ | Digits per pair at odd / even widths | Proof |
|---|---:|---|---|---|
| 2 | 36 | $\lfloor(D-36)/32\rfloor$ | 18 / 32 | [25 cores](../formal/WidthBase2.lean) |
| 3 | 114 | $\lfloor(D-114)/14\rfloor$ | 14 / 14 | [14 cores](../formal/WidthBase3.lean) |
| 4 | 30 | $\lfloor(D-30)/16\rfloor$ | 16 / 16 | [16 cores](../formal/WidthBase4.lean) |
| 5 | 1,745 | $\lfloor(D-1745)/12\rfloor$ | 12 / 12 | [12 templates](../formal/SetBase5.lean) |
| 6 | 153 | $\lfloor(D-153)/20\rfloor$ | 20 / 20 | [20 cores](../formal/WidthBase6.lean) |
| 8 | 60 | $\lfloor(D-60)/16\rfloor$ | 16 / 12 | [14 cores](../formal/WidthBase8.lean) |
| 9 | 150 | $\lfloor(D-150)/20\rfloor$ | 20 / 20 | [20 cores](../formal/WidthBase9.lean) |
| 11 | 76 | $\lfloor(D-76)/12\rfloor$ | 12 / 12 | [12 cores](../formal/WidthBase11.lean) |
| 13 | 141 | $\lfloor(D-141)/12\rfloor$ | 12 / 12 | [12 cores](../formal/SetBase13.lean) |
| $2^r$, $r\ge4$ | 73 | $\lfloor(D-73)/28\rfloor$ | 16 / 16 or 28 | [19 affine cores](../formal/WidthPowers.lean) |

The [uniform theorem](../formal/WidthAll.lean) gives a common bound of
$2^{\lfloor(D-153)/32\rfloor}$ states at every $D\ge153$ for the rows other than base 5.
Including base 5 gives $2^{\lfloor(D-1745)/32\rfloor}$ states for $D\ge1745$.
For the powers of two alone, replace 153 with 73. The [affine proof](../formal/AffineWidth.lean)
covers every exponent. For example, at 1,000 digits the base-11 construction
requires at least $2^{77}$ states, even for a machine built just for that width.

Choose the parity first and then the core with the required residue.
Fill the remaining space with pairs. In binary, odd widths use nine
digits on each side per pair, even widths sixteen. The [width proof](../formal/IntersectionWidth.lean)
places the cut after half the digits, rounded down. It also constructs
the diagonal restriction below at the same width.

## 3. Consequences for recognition and tensor rank

**Memory.** Fix an input width from the table. At the middle cut, any
two different choices of $x$ need distinct states. A suffix encoding
just one position where they differ distinguishes the two. Thus even
an automaton tailored to this width needs at least $2^m$ states.
Unbounded $m$ rules out a fixed finite automaton. The same argument
gives a lower bound of $m$ bits for exact deterministic one-pass
recognition. Grouping a fixed number of digits into larger symbols
cannot give a regular language either, since a finite automaton can
buffer a fixed number of digits and guess the initial alignment.

**Arithmetic tensor geometry.** At fixed width, arrange the indicator
of membership as a matrix indexed by the two halves. Choose the rows
and columns from the construction. The selected matrix $M$ tests set
intersection. Its complement $D$ tests disjointness. Over every field,

```math
D=\begin{pmatrix}1&1\\1&0\end{pmatrix}^{\otimes m},
\qquad \mathrm{rank}(D)=2^m,\qquad \mathrm{rank}(M)=2^m-1.
```

The factor has determinant $-1$. Subtracting $D$ from the all-ones
matrix loses at most one rank, and the empty set gives a zero row.
[Lean checks the kernels](../formal/IntersectionMatrix.lean) directly.
These exact ranks on the restriction give lower bounds for the full
middle matrices. Any exact chain of digit matrices must have an
intermediate dimension at least the corresponding rank.

**Order of the variables.** For the restricted truth table, permute
the bit variables as whole blocks. Suppose a cut splits $s$ pairs.
Let $l,r$ indicate whether a complete pair occurs to the left or right.
Then

```math
\mathrm{rank}(M)=2^s-1+l+r,\qquad \mathrm{rank}(D)=2^s.
```

After removing duplicates, complete pairs on the left can add an
all-ones row and those on the right an all-ones column. Each increases
the rank by one, as the empty row and column of the original intersection
matrix vanish. For disjointness the additions are zero. Reading each
pair together therefore keeps the restricted rank at most 3. A uniform
paired-order upper bound for full Lychrel membership remains open here.

**Nondeterminism.** For the complement, the accepted pairs consisting
of a set and its complement need distinct witnesses at the cut.
Sharing a witness would also accept both crossed pairs, forcing each
set to contain the other. This gives $2^m$ states even for a
nondeterministic scan of the complement. On the selected matrix,
membership itself can be witnessed by a single common position.

**The difference between the two conventions.** Take the time-1
palindromes obtained by varying $x$ with $y$ empty. Their $2^m$ high
halves are distinct and none ever returns to a palindrome. Crossing
two different halves destroys the initial symmetry. On these rows
and columns $L_1\setminus L_0$ therefore has the identity matrix.
[The diagonal proof](../formal/IntersectionDifference.lean) yields
nonregularity and the same nondeterministic lower bound for this set.

## 4. Random errors, ambiguity and approximation

**Randomized scans.** Suppose a single pass in ordinary digit order
returns either membership predicate with error at most $\delta$ on
**each input**, where $0<\delta<1/2$. If there are $n$ possible states
at the cut, then

```math
\log_2 n\ \ge\ m(1-h_2(\delta)),\qquad
h_2(u)=-u\log_2 u-(1-u)\log_2(1-u).
```

Use the suffix for the singleton set at position $i$. The answer must
recover bit $i$ of the prefix message. Fix the random choices for the
prefix and for each of the $m$ suffix tests so that, averaged over the
$2^m$ messages, at most $\delta m$ answers are wrong. Such a choice
exists by averaging. Each state now predicts a single bit string.
If message $x$ differs from its prediction in $d_x$ places, give it
weight $\delta^{d_x}(1-\delta)^{m-d_x}$. For each state the weights
sum to at most one, by summing over all possible messages with its
fixed prediction. Over all messages the arithmetic–geometric mean
inequality bounds the sum below by $2^{m(1-h_2(\delta))}$. This proves
the claim. Swapping the roles of the two sets proves it for the
opposite scan direction too.

**Few accepting paths.** Suppose a nondeterministic machine has at
most a fixed positive number of accepting paths per input, bounded by $a$.
The matrix $C$ of path counts on the selected inputs factors through
$n$ states at the cut. Split each path just after reading the prefix,
using one fixed convention for any empty transitions. Over the rationals,
evaluate the following polynomial entry by entry.

```math
M=1-\prod_{j=1}^{a}(1-C/j),\qquad
2^m\le\binom{n+a}{a}.
```

The constant term cancels. Each entry of $C$ is a dot product of
two vectors of length $n$. Group the terms of degree $j$ by monomial
in the first vector. There are $\binom{n+j-1}{j}$ of them, each
contributing at most rank one. Summing and using the exact rank of
$M$ gives the inequality. In particular a unique accepting path on
each positive input still needs at least $2^m-1$ states.

**Real approximation.** On the restricted matrix, let the allowed
Frobenius error be at most $\varepsilon$ times the target norm, with
$0\le\varepsilon<1$. Put $\varphi=(1+\sqrt{5})/2$. For the disjointness
matrix and the diagonal restriction, respectively, any approximating
rank $r$ satisfies

```math
r\ge (1-\varepsilon^2)(3/\varphi^2)^m,\qquad
r\ge (1-\varepsilon^2)2^m.
```

Indeed projection onto an approximant's column space retains at least
a fraction $1-\varepsilon^2$ of the squared Frobenius norm, and at most
$r$ times the squared largest singular value. For $D$ those two squared
norms are $3^m$ and $\varphi^{2m}$ by the two-by-two factor above.
For the identity they are $2^m$ and 1. For $M$ itself, the all-ones
approximation already has relative error $\sqrt{3^m/(4^m-3^m)}$ when
$m>0$. These estimates use exactly the indicated submatrices. Relative
error on a full digit matrix need not control error on a restriction.

## 5. Reproduction

```sh
python3 -B -I scripts/intersection.py
python3 -B -I scripts/intersection.py --lean
python3 -B -I scripts/quinary_sets.py --lean
```

The third command checks the twelve base-five templates and [replays their proofs](../results/quinary_sets_lean.json).
The first command compares generated tables and ordinary addition for
1,365 pairs in each of 13 bases plus 85 pairs per base-13 core and 16 pairs per core
in the seven other fixed-base width tables and five sampled instances of
the affine table. The second rebuilds the arbitrary-length
proofs with Lean 4.35.0 and replays the export in `leanchecker` and
`nanoda_bin`. The [replay report](../results/intersection_lean.json)
lists the statements and source hashes. The permuted ranks, the buffering argument and Section 4 are mathematical deductions here, outside the kernel replay.
For a different construction in which inputs **never merge**, see
[return codes](return-codes.md).
