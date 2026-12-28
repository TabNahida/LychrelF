# The exact base gap for any number of equal growth intervals

**English** · [简体中文](uniform-spacing.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Fix $s\ge2$, $g\ge1$ and $d\ge1$. A round consists of $s$ reverse-and-add steps without growth followed by one that adds a digit. Take $g$ rounds. Among pairs of different bases with **identical carry records at the first $d$ layers**, the smallest possible absolute difference is

```math
(2^s-1)^d .
```

In each base require the first $d$ opposite sums of the initial and final digits to agree, with the two ends disjoint. The sums need not agree between bases. The minimum is unchanged if we require the actual digits at both ends to return, even after **each** round. All bases here are integers at least two. The period of interest need not be the least period.

The [primitive schedule estimate](primitive-spacing.md) covers one round. Repeating it can destroy its prime-power argument. Here a change of temporal period in the digit layers forces another prime to enter the denominator. In fact each extra layer multiplies the necessary spacing by **at least** $2^s-1$, and by strictly more if the normalized offsets vary between rounds.

## 1. Four matching layers in three rounds

Use the following digits, written as decimal labels. The middle changes. The four digits on either side of it come back at steps 3, 6 and 9. Both records have the four weighted pairs $(5,1),(5,2),(2,2),(2,2)$ in every round. The bases differ by $81=3^4$.

```text
155   1 50 35 56        47        28 56 36 50
   →  1 50 35 56   28 109 145 108 28 56 36 50

236   1 77 53 86        71        42 86 54 77
   →  1 77 53 86   42  59  14  58 42 86 54 77
```

This concerns finite end matches. It gives no conclusion about palindromes at later times. The [construction](uniform-examples.md) uses a single initial middle digit for every choice of $s,g,d$.

## 2. What a record contains

Put $a=2^s$ and $D=a-1$. Index the groups $i$ cyclically, starting each group at a growth and following it by the $s$ ordinary rows. Record the [weighted pairs](cadence-radix.md) $K,L$ at layers $j=0,\ldots,d-1$. For an ordinary row let $c,r$ be the low incoming and high outgoing carries. Write $C,R$ for the $s$-bit integers formed from these carries, earliest bit first. Use $e,f$ at a growth. A prime advances one layer. A subscript $+$ advances one group.

```math
K=a(e+f)+C+R',\qquad
L=a(e'-f)+C'+R+f_+ .
```

The outer values are $e=C=R=0$ and $f=1$. Knowing $e,C,R$, division of $K-C$ by $a$ recovers $e+f$ and $R'$. Do this for all groups, then divide $L+af-R-f_+$ by $a$ to get $e',C'$. Thus two equal records have the same individual bits used in these equations. The last high carry coming from inside a growth, $f$ at depth $d$, is not required.

## 3. The denominators that control the gap

For bases $b<B$ put $M=B-b$. The offset $z_{j+1,i}$ is the growth input sum at layer $j$ less the base times $f$. Start with $z_{0,i}=0$. Subtract the two recursions and set $y_{j,i}=(z_{j,i}(B)-z_{j,i}(b))/M$.

```math
\begin{aligned}
z_{j+1,i+1}(b)&=a(z_{j+1,i}(b)+z_{j,i}(b))+K_{j,i}-bL_{j,i},\\
y_{j+1,i+1}&=a(y_{j+1,i}+y_{j,i})-L_{j,i}.
\end{aligned}
```

The first turn has $L_{0,i}=1$, so $y_{1,i}=1/D$. Let $M_j$ be the least common denominator of the $y$ values through layer $j$, starting with $M_0=1$. It divides $M$ and is odd, since closing a cycle at each layer divides only by $a^g-1$. The following stronger statement is the key.

```math
M_j/M_{j-1}\ge D,\qquad
y_{j,i}\notin\mathbb Z\quad (1\le j\le d).
```

Equality in the ratio holds exactly when the fractional parts at layer $j$ are independent of $i$. Then the earlier layers also have this property. The [period argument](uniform-period.md) proves the claim, using a [boundary check](uniform-carries.md) when the only candidate prime is a divisor of the number of repetitions. In particular a base search in an interval of width less than $D^d$ has at most one solution for a specified record.

## 4. Recovering the period from either column

For any common record through a given depth, **the $K$ column and the $L$ column have exactly the same time periods**. Require a shift to preserve every row of the column. This works for every prefix of the depth and for every shift, including those shorter than a full circuit.

Indeed no normalized offset is integral. The [carry argument](uniform-carries.md) then gives $e'=f$ and $C'=R$. If $K$ repeats, division with remainder recovers the repetition of $f,R'$ and hence of $e',C'$ by induction from the outermost layer. This gives $L$. Conversely, if $L$ repeats, the difference of the two shifted $y$ sequences satisfies a homogeneous recursion at the first affected layer. It is multiplied by $a$ at every group. Periodicity forces it to vanish. The same carry argument recovers the repetition of all bits, hence of $K$, even if one starts only with repetition of $y$ modulo one.

In particular, below the threshold $D^{d-1}(a+1)$ the record is constant across rounds, and $D^d$ divides the gap. A [sharper threshold for variation](uniform-varying.md) follows by examining where the first change can occur.

## 5. Scope of the formal proof

[Actual.bound](../formal/UniformTheorem.lean) starts with two separate [cyclic digit tables](../formal/UniformDigits.lean). It derives the lower bound from their column equations, digit inequalities and shared weighted records. [Flow.increasing](../formal/UniformRatio.lean) proves the denominator ratio and equality criterion. [Actual.periods and Actual.stable](../formal/UniformPeriods.lean) give the two-column result and the threshold above. Lean and Nanoda [replayed 4,616 declarations](../results/uniform_spacing_lean.json) and rejected a modified proof of the bound.

The translation from end matches to cyclic tables, attainability in every depth and the sharper varying-record minimum are mathematical arguments in these notes. The [independent integer checks](../tests/test_uniform_spacing.py) extract carries from sums of remainders. Run the commands below with the [proof tools](packed-digits.md) available for the second command.

```sh
python3 -B -I scripts/uniform_spacing.py
python3 -B -I scripts/uniform_spacing.py --lean
```
