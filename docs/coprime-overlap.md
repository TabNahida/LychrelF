# A coprimality obstruction for unequal growing words

**English** · [简体中文](coprime-overlap.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** A return with two growing words cannot put a nonconstant triple opposite a single repeated digit. This holds in **every base, at every return time**. The following more general restriction comes from the way a longer word overlaps its own reversal.

When both outer growing words vary, [the paired-period theorem](strip-periods.md) also compares their **least** periods in bases three and above. It applies with any number of intervening growing words.

## 1. Statement

Let $b\ge2$. Fix two nonempty words of lengths $u<w$, separated and surrounded by arbitrary fixed words. Either word can come first. For example, with $T_b$ denoting ordinary reverse-and-add, suppose

```math
W(k)=A\,U^k B\,V^k C,\qquad
T_b^p(W(k))=W(k+h),\qquad |U|=u,\quad |V|=w.
```

Here $p,h\ge1$, and the identity holds for every sufficiently large $k$ with canonical numerals. Let $r$ be the least period of the infinite repetition of $V$, so $r$ divides $w$. **If the longer word is nonconstant, then**

```math
\gcd(u,r)>1.
```

This gives a test before searching for any carries. For example, a one-digit word can never be paired with a longer nonconstant word. The conclusion needs no palindrome hypothesis. It concerns exactly two growing words. It does not assert that a common factor suffices.

The common factor matters. In [base 197](triple-197.md), put $P=(3,134,3)$ and use the first family there. Write $A(3k)=X P^k(PP)^kY$. Eighteen additions take this to $A(3k+3)$. Here $u=r=3$ and $w=6$. The example splits a single periodic word into two pieces.

## 2. Why every alignment occurs

Assume $r>1$ and $\gcd(u,r)=1$. Number positions from the low end, starting at zero. In a long periodic region the carry map of a column is constant or the identity. After one period it has settled, as in the [interior argument](periodic-bulk-dynamics.md). For the fixed number of steps here, discarding bounded margins leaves arbitrarily long periodic strips.

**Outside.** At depths well inside the first $uk$ positions, the two words face one another. If at any phase their opposite sums become constant there, the next digits on each side are constant deep in the strip. This remains true at every later phase and cannot reproduce $V$. Thus the sums stay nonconstant. At least one column in each period forces the outgoing carry. Consequently the exterior, including the overflow bit of the last step, stabilizes as $k$ increases. To see this, start with the fixed outer words and a periodic tail. On the high side the forced carry cuts off any dependence on the interior. The low carry starts at zero. This gives the same description at the next step, so induction works for all $p$ steps.

In the last addition, align the two output words on the input columns, ignoring any extra leading digit. Moving one column at a time visits all pairs of offsets modulo $u$ and $r$ by coprimality. Thus every independent choice of starting positions for the two periodic words admits the column equations below.

**Inside.** The central region has length $(w-u)k+O(1)$ and is covered on both sides by the longer word. Write $Z$ for its periodic digits, read in the carry direction. In a numeral of length $N$ with last overflow bit $e$, input columns $i,j$ paired by reflection satisfy $i+j=N-1-e$ in output coordinates. Relative to the low end of the long block, the axis advances by $w+u$ per increment of $k$ if the short block lies above it, and by $w-u$ if the short block lies below. Both strides are coprime to $r$. Thus every residue of the reflection axis occurs.

The sums and carries in this central region are periodic with period dividing $r$ at every phase. The whole neighborhood of the actual midpoint lies in the same repeated block. The same periodic sequence extends across that midpoint, since addition acts on consecutive columns. Hence the last addition can be read on a doubly infinite repetition with each of the axes just found. A constant opposite sum on any one axis would destroy all variation throughout the middle by the next step. The next return would be impossible. We call this a **flat axis**.

## 3. Two column equations

Use $x_i,y_i$ for the two output digits. Index the first side along its carry and the other side in the opposite direction. Denote the common input sum by $q_i$. The four carries are bits.

```math
x_i+b c_{i+1}-c_i=q_i=y_i+b d_i-d_{i+1}.
```

Two consequences suffice for bases four and above.

1. Two opposite outputs are equal or differ by one modulo $b$. When the positions are neighbors straddling a reflection axis, $c_{i+1}=d_{i+1}$, so their ordinary difference has absolute value at most one for $b\ge3$.
2. If both outputs lie in a common ordinary interval $`\{a,a+1\}`$ and $b\ge3$, then $c_{i+1}=d_i$. Therefore $x_i-y_i=c_i-c_{i+2}$. Sums over any number of columns differ by at most two.

Pick two neighboring unequal digits of the long word. They are $a,a+1$ in some order by the first observation. Every digit on either side can face both of them. For $b\ge4$ the only digits at cyclic distance at most one from both are $a,a+1$. The second observation now implies that the two words have the same mean. In fact summing over three common periods is enough. If $S,T$ are the digit sums in periods $u,r$, then

```math
rS=uT,\qquad r\mid T,\qquad ra<T<r(a+1).
```

This contradiction settles all bases $b\ge4$. It also settles ternary if both alphabets are contained in the same adjacent pair.

## 4. Ternary

**When both 0 and 2 occur in the long word.** Read a pair of positions inward. At $0,2$ the state $(c_i,d_i)$ must be $(1,0)$ and stays there. At $2,0$ it must be $(0,1)$ and stays there. A pair of ones swaps the two bits. Thus a 0 and a 2 separated only by ones have even distance. In particular they cannot be neighbors.

Fix one such gap from 0 to 2 of distance $m$. Every 0 is followed by 1. Indeed, pair it with that 2 and move inward once. A second 0 would give $0,1$ in state $(1,0)$, impossible. Complementing digits and carries gives the same statement for 2.

Two successive non-ones cannot be zeroes at even distance. Otherwise reflect the segment `0 1…1 0 1` about its center. The first two pairs $0,1$ and $1,0$ force $d_1=c_2=1$. Subsequent pairs of ones preserve $c$ at even indices. At the second zero the pair is $0,1$, which requires $c=0$.

Now start any 0 opposite the fixed 2. Before distance $m$, a first non-one on the 0 side would face a 1. At odd distance the state is $(1,0)$ and requires the non-one to be 2, contradicting the even distance for a change of extreme. At even distance the state is $(0,1)$ and requires it to be 0, contradicting the shifted segment test. At distance $m$ the opposite digit is 0. The state $(0,1)$ rules out 1, and the shifted test rules out 0. We have proved that **every 0 has its next 2 at exactly the same distance**, with only ones in between. Complementing gives the analogous fixed distance from 2 to 0. The word therefore repeats a block with one 0, one 2 and all other digits 1. The axis exchanging the two extreme positions has constant sum two.

**When the long word uses only 0 and 1.** Complement if needed. Write $y$ for this word and $x$ for the short one outside. Suppose $x_i=2$. For each alignment the column equation forces $c_i=y_i$ and $d_{i+1}=1-y_i$. Align a transition $0,1$ in $y$ here. This gives $c_{i+1}=0$, so $x_{i+1}$ cannot also be 2. The next column now has two ordinary adjacent digits, giving

```math
c_{i+2}=d_{i+1}=1-y_i.
```

If $x_{i+2}=0$, this implies $y_{i+2}\le y_i$ for all alignments. If $x_{i+2}=1$, the inequality is reversed. Either way cyclicity forces period two. If $x_{i+2}=2$, we get $y_{i+2}=1-y_i$. Both outcomes give a flat axis, since the nonconstant possibilities are rotations of `01` and `0011`. Thus the short word cannot contain 2. Section 3 now applies.

## 5. Binary

Read the following six segments in the carry direction, centered on the input reflection axis. None can occur. To check a segment, enumerate all symmetric lists of raw sums in $`\{0,1,2\}`$ and both initial carries. Allow all three sums even for a single center column, since a translated axis need not pass through the actual middle digit.

`0010` · `1101` · `000111` · `111000` · `0001100` · `1110011`

Every segment of the periodic word must pass this test because every axis occurs. Once a run contains two equal digits, the next run has length at least two, by the first two prohibitions. Periodicity gives that lower bound everywhere. A run of length at least three cannot be followed by three or more, by the next two prohibitions. It cannot be followed by exactly two either, by the last two. The word must therefore alternate in singles or in pairs. Both give a flat axis, finishing the proof.

## 6. What the kernels check

The [Lean theorem](../formal/Overlap.lean) `Overlap.movingAxis` starts from **one** outside alignment, a progression of central axes, and periodic words in the two readings of the longer strip. It derives all offsets and proves the existence of a flat axis for every base. The reduction from finite growing numerals to those strips and the loss of variation after a flat axis are the arguments of Section 2. The [replay](../results/overlap_lean.json) includes the separate binary, ternary and larger-base proofs. The first command checks the examples by direct addition. The second also replays the proofs.

```sh
python3 -B -I scripts/overlap.py
python3 -B -I scripts/overlap.py --lean
```
