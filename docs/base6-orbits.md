# Arbitrary coded orbits in base six

**English** · [简体中文](base6-orbits.zh-CN.md) · [Topic index](topics.md)

## 1. Statement

Let $T$ be ordinary reverse-and-add in base six. Write all strings most
significant digit first. Let $C$ be the following 100-digit word,
including its first zero. Join its two lines.

    04400111401024535503154353100331002411005252201151
    10421523524550143051425514524012100453200042100153

For a finite word $w$ over the three symbols $0,1,2$, including the
empty word, form $L(w)$ by concatenating the left blocks in order and
$R(w)$ by concatenating the right blocks in **reverse symbol order**.
Keep the digits of each individual block in the order shown.

| Symbol | Left | Right | Weight |
| --- | --- | --- | ---: |
| 0 | 0 | 5 | 1 |
| 1 | 033 | 533 | 3 |
| 2 | 0220 | 5522 | 4 |

With the bar denoting digitwise complementation $d\mapsto5-d$, define
the following two words for $k\ge0$.
```math
A_w(k)=13343\,0^k\,L(w)\,C\,R(w)\,5^k\,52443,
```
```math
B_w(k)=133535\,5^k\,\overline{L(w)\,C\,R(w)}\,0^k\,003443.
```

**Theorem.** Each word is an ordinary Lychrel number. For $F=A,B$,
```math
T^{12} F_w(k)=F_w(k+3).
```
Strip any initial zero symbols from $w$, increasing $k$ by one per
symbol removed. Two such forward trajectories intersect exactly when
their family, remaining code and residue of $k$ modulo three coincide.

For example, $w=12$ inserts 0330220 on the left and 5522533 on the
right in family A. Its trajectory cannot meet the empty code or the
code 21, even after different numbers of additions. For the empty
code and $k=0$, A has decimal value

    10562406153626495231675202857449647301439333323137209029556334995196586095043624230795

The theorem and the separation of the normalized codes are
[kernel checked](../formal/CodedLychrel.lean). For a direct way to
generate examples, run

~~~sh
python3 -B scripts/base6_orbit.py 12 --k 2 --step 36
python3 -B scripts/base6_orbit.py 21 --family B --decimal
python3 -B scripts/verify_base6_orbits.py
~~~

## 2. The four local transitions

For A, use the following blocks and exterior ends at each phase $i$.
Each cell lists the left and right words with a slash between them.

| $i\bmod4$ | 0 | 1 | 2 | Ends of A | Ends of B |
| ---: | --- | --- | --- | --- | --- |
| 0 | 0/5 | 033/533 | 0220/5522 | 13343/52443 | 133535/003443 |
| 1 | 5/0 | 412/304 | 2515/0143 | 52212/31214 | 522240/543214 |
| 2 | 0/5 | 022/522 | 0033/5335 | 13343/52443 | 133502/025443 |
| 3 | 5/0 | 251/143 | 5412/3040 | 52212/31214 | 522423/235214 |

For B complement the three block columns and the central word. Use
its own ends. At step $i\ge0$ the code inside the ends is $w$ with
$k+\lfloor i/4\rfloor$ extra zero symbols prepended. In both families
the first and last digits are 1 and 3 or 5 and 4. This proves the
mismatch once the transitions are checked.

For a string $U$ let $`[U]`$ be its value, $`U^*`$ its string reversal and
$`S(U)=[U]+[U^*]`$. Write $c=1$ on even phases of A and $0$ on odd
phases, exchanging the bits for B. Put $h=1-c$, $u=1$ on phases
$1\bmod4$ and $d=1$ on phases $3\bmod4$, with both indicators zero
elsewhere. Define
```math
H=h-5uc,\quad B_0=6^d,\qquad D=5hd.
```

Say a transition from a width-$`m`$ middle $U$ to $V$ fits if
```math
|V|=m+u-d,\qquad S(U)+c=H6^m+B_0[V]+D. \qquad\text{(1)}
```
Here $V$ excludes the extra pair added on phase $3\bmod4$.

**Core.** Start at $C$ for A. At each step add its fixed-width
reversal and $c$. Remove the top carry $h$. On phase $1\bmod4$
prepend a zero. On phase $3\bmod4$ remove the final 5. The twelve
steps return to $C$. This is twelve ordinary integer checks. The
widths are 100, 100, 101, 101, repeated three times. The numerical
words for [all stages](../results/base6_orbits.json) are included for
reproduction. Equation (1) holds for B by complementation, since
$S(\bar U)=2(6^m-1)-S(U)$. In particular a leading 5 on the longer
complementary row contributes the correction $-5uc$ in $H$.

**Insertion lemma.** If (1) holds, it also holds on surrounding $U$
with one symbol's blocks $x,y$ and $V$ with the next row's blocks
$X,Y$. Put $`t=6^{|x|}`$ with all four lengths equal. Substitution
of (1) in the concatenation formula
```math
S(xUy)=([x]+[y^*])t6^m+tS(U)+[y]+[x^*]
```
reduces the assertion to the two equalities
```math
[x]+[y^*]+H=Ht+6^u[X],\qquad
[y]+[x^*]+t(D-c)+c=B_0[Y]+D. \qquad\text{(2)}
```
The block table satisfies both. For example, the transition
033/533 to 412/304 has $c=1$, $H=D=0$. The first equality is
$21+131=152$, the second is $201+126-216+1=112$ in decimal.
Induct from the innermost letter out, including any number of zero
letters.

**Exterior.** Use $x,y,X,Y$ for the two successive ends instead.
When $d=1$ the next middle is $V$ surrounded by the next zero block,
whose left and right values are $5c,5h$. When $d=0$ it is $V$ alone.
Expanding the ordinary sum gives
```math
[x]+[y^*]+H=6^u(B_0[X]+5cd),\qquad
[y]+[x^*]-ct=[Y]. \qquad\text{(3)}
```
The last two columns of the table satisfy (3). This finishes the step
and proves the return. The [integer verifier](../scripts/verify_base6_orbits.py)
checks (1), (2), (3) for every row and both families. Its extra
17,568 literal additions are regression controls. Induction on
arbitrary words and the return identity carry the infinite conclusion.

## 3. Separation and counting

After any common point, continue until the first trajectory next
reaches phase zero. Equality of the first four digits forces the
other family to be the same and its phase to be even. Equal lengths
exclude phases 2, 6 and 10 by parity. At phases 0, 4 and 8 the
central 100 digits are pairwise different and always occupy the
geometric center, so both phases are zero. Read off the left code
between the ends and the fixed core, undoing complementation for B.
A second digit 3 gives 033, a second digit 2 gives 0220, and a
missing or zero second digit gives the one-letter block 0.
This removes the whole code uniquely. Each complete return prepends
three zero symbols. This proves necessity of the stated criterion.
For sufficiency, advance the shorter padding by full periods.

For a fixed family let $n$ measure extra digit pairs above the empty
code at $k=0$. The lengths are $110+2n$ for A and $112+2n$ for B.
The generating functions for words of weight $n$ and for disjoint
orbits by the least weight of a representative in that family are
respectively
```math
F(x)=\frac1{1-x-x^3-x^4},\qquad (1-x^3)F(x).
```
Indeed, forbidding the prefix 000 selects exactly one word from
each orbit. Since the denominator factors as
$(1-x-x^2)(1+x^2)$, both counts are $\Theta(\varphi^n)$,
$\varphi=(1+\sqrt5)/2$. The statement concerns infinitely many
distinct, pairwise nonmerging trajectories. It does not follow just
from the existence of infinitely many starting integers.

For a second count, split each mirrored pair arbitrarily while
preserving its sum $q$. There are $`6-|5-q|`$ ordered splits. Exclude
zero leading digits. At least one odd sum in the fixed part prevents
an initial palindrome. Every split has exactly the same first image.
Distinct codes of a fixed weight have disjoint split sets by separation.
The three blocks contribute factors 6, 60 and 360. For example, the
sums in the last block are 2, 4, 7, 5. The resulting count per family
at each weight is the coefficient of
```math
\frac{K}{1-6x-60x^3-360x^4},
```
where $K=693315970856386560000000000000$ for A and
$K=3327916660110655488000000000000$ for B. These counts allow
mergers. Consequently the number of ordinary Lychrel integers below
$6^D$ is $\Omega(\lambda^{D/2})$, where
$\lambda^4=6\lambda^3+60\lambda+360$ and
$`7.764368<\lambda<7.764369`$. For the lower bound, use the first
four positive coefficients and induction in the recurrence.

## 4. Relation to the known families

[Tyler B. Hughes](https://mathdiscoveries.org/results/lychrel-base-6-families)
gives two base-six families and six disjoint forward trajectories.
His [walkthrough](https://mathdiscoveries.org/walkthroughs/lychrel-base-6-families)
credits Kusayama's two-run approach. [MathWorld](https://mathworld.wolfram.com/LychrelNumber.html)
also describes the six trajectories.

The empty-code cases here join those trajectories. In the notation
of that construction $T^4 y(k)=A_{\emptyset}(k)$ and
$T^4 x(k)=B_{\emptyset}(k)$. To compare, remove the outer zero
symbol from the phase-eight core to obtain the 98-digit middle of
the corresponding earlier family. For $k\ge1$ the phase-eight
formula with $k-1$ padding pairs applies without any change to the
proof. Four steps add one pair. The $k=0$ case is direct integer
addition. The shorter cores and the literal controls are recorded
by the verifier. Every reduced nonempty code here avoids those six
trajectories. No assertion of priority is needed for any of these
identities.
