# All widths of the 27-pair decimal exception

**English** · [简体中文](decimal-spacing.zh-CN.md) · [Topic index](topics.md)

**★ Tab Ye · LychrelF.** Can a decimal orbit pass through a palindrome and recover its first and last 27 digits within 47 additions? For inputs long enough to compare 27 positions the complete list of possible lengths is

```math
63,\quad 65,\quad 66,\quad 67,\quad 68,\quad\ldots
```

Only **64** is missing from 63 onward. The [28-pair exclusion](decimal-palindrome.md) and its shortest examples force the palindrome to occur at step 27 and the return at step 40. They give the same length restriction for matches of sums. The finite check below completes the exclusion of 64. All positive cases here recover the actual digits.

## 1. The gap at 64

The two surviving cuts from the earlier calculation leave a 10-digit middle at width 64. Each has $19^5=2476099$ possible vectors of five pair sums. Check them by the same fixed-width addition as for 63 digits. Both give zero hits. Each vector fixes the first addition, so there is no dependence on the split of each pair.

For each length from 65 through 131, take the pair sums of the shortest digit example $x$, continued by zeros after the 63rd position. Keep the two outside words unchanged. Vary just the three innermost pairs and, if present, the center digit. The [C++ fill search](../scripts/decimal_fill.cpp) finds a solution at every such length. Its [67 short codes](../results/decimal_spacing.json) specify the number of varied pairs and an integer key. First read the middle digit in radix 10 at odd length, then read the changed sums in radix 19 from the inside out.

## 2. A construction for every width from 132

Write $x_i=T^i(x)$ for the shortest digit example, $0\le i\le40$. Choose a finite palindromic list of integers $m_1,\ldots,m_r$, each at least 69. Put $r+1$ copies of $x$ in a row. Adjacent starting positions differ by $m_j$, so there are $m_j-63$ zeros between these copies. One spacing suffices for every width $N\ge132$ by taking $m_1=N-63$.

**Why the spacing can be as short as 69.** At time $i$ write $x_i=A_i C_i$ with $|A_i|=\lfloor |x_i|/2\rfloor$. For a single spacing $m$, let the two-copy result at this time be $A_i B_i(m) C_i$. The following facts hold.

1. $B_i(m)$ has exactly $m$ digits. At time 27 it is a palindrome.
2. For $m\ge78$ the copies fit without overlap up to time 40, since every $x_i$ has at most 78 digits. In particular $B_i(m)=C_i\,0^{m-|x_i|}A_i$. Reversal of the padded copies and addition give the next two-copy number directly, even when the original number ends in zero.
3. For $69\le m\le77$, [check the nine cases](../scripts/decimal_spacing.py) by ordinary addition. Overlap can change the middle, so asserting a product by $10^m+1$ throughout would be unjustified.

**Why every symmetric list works.** Claim that the actual numeral at time $i$ is

```math
A_i B_i(m_1) \cdots B_i(m_r) C_i .
```

For a word $V$ let $[V]$ be its value, $V^*$ its fixed-width reversal. To go from one phase to the next, consider the input plus its reversal minus the proposed output. In the reversal the blocks appear in the same order of lengths because the spacing list is symmetric. Put $P_j=10^{m_{j+1}+\cdots+m_r}$. The difference therefore has the form

```math
aP_0+c+\sum_{j=1}^r f(m_j)P_j.
```

Here $a$ collects the leading contributions of $A_i,C_i^*,A_{i+1}$ with the corresponding trailing widths, $c$ collects the trailing contributions, and

```math
f(m)=10^{|C_i|}[B_i(m)]+10^{|A_i|}[B_i(m)^*]
      -10^{|C_{i+1}|}[B_{i+1}(m)] .
```

The empty list gives $c=-a$. Each one-element list gives $f(m)=a(1-10^m)$. Substituting makes the sum telescope to $a(1-P_0)$, proving the claimed word at every step. At step 27 the two outside halves are reversals of each other, and the inserted blocks read the same backward. At step 40 the ends still match. At every other time the first eight pairs already contain a mismatch.

## 3. Counting inputs and distinct palindromes

At **1,000 digits**, the spacing family alone gives more than **2.54 × 10³¹⁸** inputs with matching digits. They pass through **84,814,248 different palindromes**. These counts are exact within the construction. Other families may contribute further examples.

Different spacing lists give different palindromes. Delete the outside 36 digits on each side at step 27. The remaining blocks form a prefix code. For $m\ge72$, each starts with $C_{27}$, followed by $m-72$ zeros and then $A_{27}$, whose first digit is one. For $m=69,70,71$, the first 36 digits differ from $C_{27}$ and from each other. Thus the marked palindrome determines the list uniquely.

For a fixed list, split the sums of opposite digits in every possible way. All these inputs have the same first output, so they have the same marked palindrome. The 63-digit template gives 63 sums $q_0,\ldots,q_{62}$, read from one end all the way to the other. Put

```math
w_j=\min(q_j+1,19-q_j),\qquad H=\prod_{j=0}^{26}w_j,\quad
R=\prod_{j=0}^{30}w_j,\quad P=\prod_{j=0}^{62}w_j .
```

Two copies in opposite positions contribute $P$ **independent** choices. Each of the 63 positions in one copy pairs with a position in the other. The digits within a single copy may now differ from those of $x$. A central copy contributes $R$ because the center digit is determined. The zeros between copies are forced. Fixing the first and last 27 digits divides the count by $H$. Asking for sums only divides it by two because $q_0=1$ and the leading digit cannot be zero.

Use $z$ to count digits beyond the original 63. One central spacing contributes $X$, and a reflected pair contributes $Y$. Sum first over lists of even length, then over lists of odd length.

```math
X=\frac{z^{69}}{1-z},\qquad Y=\frac{z^{138}}{1-z^2},\qquad
F=\frac{R+P X}{1-PY}.
```

The coefficients of $z^{N-63}$ in $F/H$, $F/2$ and $(1+X)/(1-Y)$ count the inputs with matching digits, the inputs with matching sums and the distinct visited palindromes, respectively. The first two series start with the two counts at width 63. Their coefficients only count the spacing family, with no finite fill added.

The exponential growth factors are the unique real roots greater than one of $\lambda^{138}-\lambda^{136}=P$ for inputs and $\lambda^{138}-\lambda^{136}=1$ for palindromes. They lie in $(2.21869,2.21870)$ and $(1.02285,1.02286)$. To see that these are limits along **all** large widths, work separately in each parity. In the variable $z^2$ the denominator is $1-z^2-Pz^{138}$ after clearing fractions. The two positive exponents 1 and 69 in that variable are coprime, so the triangle inequality leaves a single simple dominant pole. Both parities have positive numerators there. The same argument works with $P=1$.

## 4. What the kernels verify

[DecimalLengths](../formal/DecimalLengths.lean) proves that duplicating a word at any spacing at least 78 commutes with each of the required additions. [DecimalTable](../formal/DecimalTable.lean) checks a witness at every width from 65 to 140 and combines the cases. In particular, Lean proves the following statement with no upper bound on $N$.

```math
\begin{aligned}
&N=63\ \lor\ N\ge65\\
&\quad\Longrightarrow\ \exists x,\quad 10^{N-1}\le x<10^N,\\
&\qquad T^{27}(x)=\mathrm{rev}(T^{27}(x)),\quad
\mathrm{Agree}_{27}(x,T^{40}(x)).
\end{aligned}
```

The [kernel report](../results/decimal_lengths_lean.json) covers existence. The 64-digit exclusion and the counts use the finite checks and arguments above. The last command prints a concrete input.

```sh
xmake -b decimal_middle
xmake -b decimal_fill
python3 -B -I scripts/decimal_palindrome.py
python3 -B -I scripts/decimal_spacing.py --search --lean --width 1000
python3 -B -I scripts/decimal_spacing.py --width 65 --example
```
