# Minimum return lengths in small bases

**English** · [简体中文](word-exterior.zh-CN.md) · [Topic index](topics.md)

## 1. Results

**★ Tab Ye · LychrelF.** The 20 additions in the
[ternary construction](ternary-lychrel.md) are optimal even if any
number of different words can grow simultaneously. Moreover, through
29 additions **only 20** is possible. The minima in bases five,
six and nine are **22, 12 and 10**, respectively.

Use ordinary reverse-and-add $T_b$. For fixed words $X_i$, nonempty
words $U_i$ and positive integers $m,p,h$, require a canonical numeral
and the following identity for every sufficiently large integer $k$.

```math
W(k)=X_0 U_1^k X_1\cdots U_m^k X_m,\qquad T_b^p W(k)=W(k+h).
```

There is no bound on the lengths of the fixed pieces. A return
length need not be primitive. Exclusions allow palindromes.
The rightmost column gives the full set of possible $p$ in the
tested range. It also gives a palindrome-free witness at the next
length when that proves a minimum.

| Base | Through | Possible lengths and witnesses |
|---:|---:|---|
| 3 | 29 | [20](ternary-lychrel.md) |
| 4 | 5 | None. [6 works](short-period-minima.md). |
| 5 | 21 | None. [22 works](quinary.md). |
| 6 | 11 | None. [12 works](base6-orbits.md). |
| 7 | 42 | [None, by a separate computation](seven-returns.md) |
| 8 | 7 | None. [8 works](paired-periods.md). |
| 9 | 11 | [10 with two runs](paired-periods.md) or [one four-digit word](nine-word.md) |
| 10 | 47 | [None, by a separate computation](decimal-circuits.md) |
| 11 | 5 | None. [6 works](paired-periods.md). |
| 12 | 13 | None |
| 13 | 9 | None. [10 works](base13-one-run.md). |
| 14 | 15 | None |
| 15 | 21 | None |
| 16 | 9 | None. [10 works](paired-periods.md). |

The ternary result also forces a shape. After restricting $k$ to a
progression of difference $h$ and shifting its origin, every 20-step
return has one of the following forms, with fixed $X,C,Y$.

```math
X\,0^{6k} C\,2^{6k}Y,\qquad X\,2^{6k} C\,0^{6k}Y.
```

The additions that take a seed **into** a returning family do not
count toward $p$. The result is about this form of proof of infinite
avoidance. In particular it does not give a decision about 196.

## 2. An exterior test that allows different words

As in the [least-base problem](word-returns.md), absorb $h$ into
the words so that $h=1$. The number of overflows in one round is
$g=\sum_i |U_i|$. One and two additions are impossible. For the
remaining lengths apply the [endpoint bounds](universal-exterior-growth.md).

```math
p\le (1+\lfloor\log_2 b\rfloor)g,\qquad
3g\le2p\quad (b=3,4),\qquad 2g\le p\quad (b\ge5).
```

Hold the overflow schedule fixed along an unbounded sequence of
parameters. In the first $k-O(1)$ pairs the initial and final words
agree at both ends. Read a pair at a time, using the
[exterior equations](paired-periods.md) at all $p$ phases. We recall
the rule. If $q$ is the pair sum at this phase and $y,x$ are the
high and low output digits, then $x+y$ is the sum at the next phase.
With coefficients $(\alpha,\beta)$ the next inward cut is

```math
A=q+b\alpha-b^u y,\qquad bB=q+\beta-b^d x,\qquad
-1\le A<b^u,\qquad 1-b^d\le B\le1.
```

Initially all coefficients are zero. An ordinary step O has
$(u,d)=(0,0)$ and an overflow H has $(1,0)$. Only the outermost high
digits must be positive. Close the sums cyclically around time.

The two outside digit streams are periodic beyond a bounded prefix.
For one growing block both periods divide $g$. For two different
outer blocks their widths $a,z$ satisfy $a+z\le g$. With the two
periods aligned, the carry map over one full period is constant or
the identity on a bit, so it settles within one copy. Induct over
the fixed number of phases. Shifts, carries and buffered digits
change the bounded margins, but all cuts in the remaining interval
are periodic. The primitive length of their closed walk must divide
at least one of the following integers.

```math
g,\qquad \mathrm{lcm}(a,z)\quad (a,z\ge1,\ a+z\le g).
```

In bases five and seven set aside strictly alternating schedules,
which are [impossible at every length](alternating-strips.md).
The [report](../results/word_exterior.json) covers the remaining
17,980 schedules outside base ten. It has 20,461,833 vertices and
20,454,655 edges. Ternary alone contributes 10,787,207 vertices.
Two primitive walks of length four occur in base nine, both with
$p=10$, $g=4$. No two distinct outside blocks of combined width at
most four admit this period. Thus this case must grow a single word.
The [base-nine construction](nine-word.md) realizes it.

All other eligible walks reduce to single edges with unique labels.
For each such edge there is a bit $c_i$ per phase. With $n=b-1$ the
two output streams and coefficients on that edge are

```math
y=n c_i,\qquad x=n(1-c_i),\qquad
\alpha=b^u c_i-1,\qquad \beta=1-b^d(1-c_i).
```

## 3. Why a finite separator cannot start a different pattern

A separator on either side is at depth $jk+O(1)$, where $j$ is
the total growing width already passed on that side. Test the
integer slopes in order, starting at one and stopping before $g/2$.
Suppose the neutral strip reaches depth $jk-O(1)$.

1. Choose $j$ overflow steps. In phase $i$ remove $jk-C+f_i$
   pairs, where $C$ is a sufficiently large constant and $f_i$
   counts the chosen steps before phase $i$. Use L with
   $(u,d)=(0,1)$ on a chosen step. Removing the additional output
   pair gives exactly the neutral coefficients above. The recorded
   choice is the first $j$ overflows, or in ternary the first $j$
   even-numbered ones counting from zero.
2. We have $f_0=0$ and $f_p=j$. Hence an interface at slope $j$
   aligns in the first and last words, including its entire fixed
   separator. On a side with no interface a crossing block is
   already constant. The first and last words agree in the new
   coordinates up to depth $\min(j+1,g/2)k-O(1)$ measured from
   the original ends. Use the actual intermediate additions.
   Their sums therefore close around time in these coordinates.
3. Starting on the neutral cut, remove only its self-loop at the
   root and unfold all other paths. For the 91 tests recorded in
   the report, the loop is unique and the trees together have
   4,784,733 vertices. Every departure ends within 27 layers.
   Thus all but a bounded final margin of each interval must still
   use that loop. This forbids even an isolated change in a separator.

Two cases where we stop the induction early are treated below.
Otherwise it reaches within a bounded distance of the middle.
For odd $g$ the middle lies deep in one growing block. That block
would have to be constant with two different digits. For even
$g$, only a bounded middle remains between constant strips of
the same growing width. Remove the neutral padding, aligning each
overflow by H for even input length or L for odd length. Test
[closure of the remaining words](paired-periods.md) for both
starting parities. No choice of finite gap escapes this test.

The only accepting neutral schedules, up to time rotation and
simultaneous carry complement, are as follows. The last column
is the growth in one round. The ternary row gives the shape
claimed in Section 1.

| $b$ | $p$ | Overflow | Carries | $g$ |
|---:|---:|---|---|---:|
| 3 | 20 | `00111001110011100111` | `11010110101101011010` | 12 |
| 9 | 10 | `0001100011` | `0000100001` | 4 |

## 4. The two shorter residual tests

**Ternary, 15 new digits.** Two schedules survive, three copies of
`00111011` and five copies of `00111`. Testing slopes one through
five forces both outer runs to depth $6k-O(1)$. The middle lies
in a growing block. If this block extends into either forced portion
by unboundedly many digits it is constant. Otherwise its width is at
most three.

A constant middle of length tending to infinity stays constant near
its midpoint for any fixed number of additions. Each addition can
disturb only a bounded margin. Starting far enough along the family
and using the return would give a permanently flat center, contrary
to the [center theorem](centre-split.md). A repeated word of width
two must also be constant by [period-two collapse](periodic-bulk-dynamics.md).
The local proof applies to the middle itself, with reflection inside
the same repeated word.

For width three the middle block must start at slope six on both
sides. Its alignment modulo three from the right is unchanged after
one round, since six and fifteen are multiples of three. Let $a$ be
the total length modulo three. Index the digits $v_i$ from the low
end modulo three. Use cyclic carries to add the three sums

```math
q_i=v_i+v_{(a-1-i)\bmod3},\qquad i=0,1,2.
```

If all sums are two the output is constant. Otherwise there is a
unique cyclic carry. Update $a$ by the overflow bit. Testing 24
nonconstant triples, three initial axes and every distinct time
rotation gives 576 and 360 cases respectively. None returns.

**Base six, five new digits.** At ten steps the surviving schedule
and carry word are both `0101010101`. The first $k-O(1)$ pairs are
forced. The same reasoning bounds any nonconstant middle block
by width three. For width three the only possible starting slope
on either side is one. Use the shifted cut `OLOHOHOHOH`. The
resulting graph has 17,759 vertices and 17,880 edges. For periods
one through three, all closed walks repeat one of six neutral
self-loops. None can supply a nonconstant triple. Width two again
collapses.

A constant digit $d$ returning after ten steps must satisfy
$`(2^{10}-1)d\equiv0\pmod5`$, by doubling the central digit modulo
five. Only 0 or 5 is possible. The center theorem excludes both.

## 5. Reproduction and scope

The [C++ search](../scripts/word_exterior.cpp) enumerates closed
outer-sum schedules without using the growth bounds. The
[Python verifier](../scripts/word_exterior.py) generates them
separately by growth. Both use original cut coordinates. C++ traces
closed walks from heads of depth-first back edges. Every cycle
contains such an edge. Python removes sources, computes strongly
connected components and tests all admissible closed walks, including
those revisiting vertices. It also checks that a cyclic edge cannot
have two different digit labels.

Only after this test do we identify time rotations and carry
complements of neutral cuts. Python independently unfolds the
[interface searches](../scripts/decimal_layers.cpp). The
[center solver](../scripts/paired_periods.cpp) and its
[independent audit](../scripts/audit_paired_periods.cpp) compare
the layers through the first accepting depth or exhaustion.
The general exclusions use finite programs. The positive examples
have separate certificates.

```sh
xmake build word_exterior
xmake build decimal_layers
xmake build paired_periods
xmake build audit_paired_periods
python3 -B -I scripts/word_exterior.py --bin-dir build/native
```
