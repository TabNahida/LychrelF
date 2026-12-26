# Two universal block lifts of every returning core

**English** · [简体中文](universal-core-lifts.zh-CN.md) · [Topic index](topics.md)

Every core satisfying the exact two-map return can be enlarged by either
of two explicit block constructions. The result holds uniformly in the
base, the original core width, and the number of inserted blocks. It
recovers both previously derived base-26 block families and gives two
infinite core families in base 1286, of widths $17n+7$ and $18n+7$.

Combining the latter with the certified base-1286 outer words proves
two-parameter Lychrel families: the core parameter $n\ge0$ is independent
of the shell parameter $k\ge1$. This is a positive closure theorem within
each accepting base. It does not produce a new base or prove infinitely
many distinct accepting bases. No novelty claim is made.

The two block types can also be mixed in any palindromic sequence of
the symbols A and B. The palindrome condition is on the block symbols,
not on the resulting digit words. Section 4.1 proves this extension.

Subsequent results prove an [inverse and unique primitive-root theorem
for lift B](core-lift-normal-form.md), and [pairwise tail separation with
an exact counting function](base1286-mixed-tail-separation.md) for the
base-1286 mixed family.

## 1. Fixed-width assumptions and the two constructions

All words are most significant digit first. Fix $b\ge2$, let $M=b-1$
denote one digit, and let $\overline X$ be digitwise complement to $M$.
Complement and reversal retain the complete stated width, including zeros.
Let $W,Z,F,Y$ have widths $\ell,\ell+1,\ell+1,\ell+2$, with $\ell\ge1$,
and values $w,z,f,y$. Assume they are valid digit words satisfying

```math
\begin{aligned}
z&=w+bR_\ell(w)+b-1-b^\ell,\\
f&=z+1+R_{\ell+1}(z),\\
y&=f+bR_{\ell+1}(f)+b-1-b^{\ell+1},\\
y+1+R_{\ell+2}(y)&=(b-1)b^{\ell+1}+bw.
\end{aligned} \qquad\text{(1)}
```

Thus the core map takes $W$ to $F$ and then to $MW0$, with both width
constraints satisfied. The intermediate words $Z,Y$ are part of the
given chain, not extra existence assumptions.

Choose either row of the following table. Juxtaposition denotes word
concatenation; `00` and $MM$ each have two digits.

| Lift | $H_W$ | $H_Z$ | $H_F$ | $H_Y$ | Common block width $L$ |
| --- | --- | --- | --- | --- | ---: |
| A | $W0\overline F M$ | $Z\overline Y$ | $F0\overline W M$ | $Y\overline Z$ | $2\ell+3$ |
| B | $W00\overline W MM$ | $ZM\overline Z0$ | $F0\overline F M$ | $Y\overline Y$ | $2\ell+4$ |

For every integer $n\ge0$, set

```math
(W_n,Z_n,F_n,Y_n)
=(H_W^nW,\ H_Z^nZ,\ H_F^nF,\ H_Y^nY). \qquad\text{(2)}
```

**Theorem.** The words in (2) satisfy (1) with $\ell$ replaced by
$\ell+nL$, and the last word is exactly $MW_n0$. In particular,
every $W_n$ is an exact returning core.

All displayed words use valid digits. Their widths are respectively
$\ell+nL$, $\ell+1+nL$, $\ell+1+nL$, and $\ell+2+nL$.
Consequently, once the integer identities are proved, every required
intermediate width bound follows from the displayed words themselves.
There is no additional carry assumption or large-$`n`$ condition.

## 2. The geometric-sum reduction

Write $B=b^\ell$, $r=b^L$, and

```math
S_n=1+r+\cdots+r^{n-1},\qquad S_0=0,\qquad
r^n=1+(r-1)S_n.
```

If a block $H$ of width $L$ and value $h$ is repeated before a tail
$C$ of width $a$ and value $c$, then

```math
\begin{aligned}
\mathrm{val}(H^nC)&=c+h b^a S_n,\\
R_{a+nL}(\mathrm{val}(H^nC))
&=R_a(c)+\bigl(R_a(c)(r-1)+R_L(h)\bigr)S_n.
\end{aligned} \qquad\text{(3)}
```

The second line follows by reversing the complete word to
$C^{\mathrm{rev}}(H^{\mathrm{rev}})^n$. Also,
$b^{a+nL}=b^a+b^a(r-1)S_n$. Every equation in (1) therefore reduces
to equality of its constant term and its coefficient of $S_n$.
The constant terms are exactly the assumed equations (1).

Put $`w^*=R_\ell(w)`$, $`z^*=R_{\ell+1}(z)`$,
$`f^*=R_{\ell+1}(f)`$, and $`y^*=R_{\ell+2}(y)`$. Define

```math
g=y+y^*+1=(b-1)bB+bw. \qquad\text{(4)}
```

For a fixed-width word $X$ of width $a$ and value $x$,
$\mathrm{val}(\overline X)=b^a-1-x$ and
$`R_a(\mathrm{val}(\overline X))=b^a-1-R_a(x)`$.
These two identities give all block values below.

## 3. Lift A: all intermediate block and coefficient formulas

Here $r=b^3B^2$. Write $h,j,q,s$ for the values of
$`H_W,H_Z,H_F,H_Y`$, respectively. Direct concatenation gives:

| Block | Value | Fixed-width reversal |
| --- | --- | --- |
| $H_W$ | $h=b^3Bw+b^2B-bf-1$ | $`r-bB(1+f^*)+w^*`$ |
| $H_Z$ | $j=b^2B(z+1)-y-1$ | $`r-bB(1+y^*)+z^*`$ |
| $H_F$ | $q=b^2Bf+bB-bw-1$ | $`r-b^2B(1+w^*)+f^*`$ |
| $H_Y$ | $s=bB(y+1)-z-1$ | $`r-b^2B(1+z^*)+y^*`$ |

For example, the first block has value
$w b^{\ell+3}+b(b^{\ell+1}-1-f)+(b-1)$, which gives $h$.
Its reverse begins with digit $b-1$, followed by the reverse of
$\overline F$, then zero, then the reverse of $W$. Its value is

```math
(b-1)b^{2\ell+2}+(bB-1-f^*)bB+w^*
=r-bB(1+f^*)+w^*.
```

Substitute the table into (3), and then use (1). The four coefficients
of $S_n$ on the left sides of the desired chain simplify as follows:

| Equation | Coefficient after using the original core identities | Required coefficient |
| ---: | --- | --- |
| 1 | $r(z+1)-bB(y+1)$ | $bB j$ |
| 2 | $r(f+1)-bB(g+1)$ | $bB q$ |
| 3 | $r(y+1)-b^2B(z+1)$ | $b^2B s$ |
| 4 | $r(g+1)-b^2B(f+1)$ | $(b-1)bB(r-1)+bB h$ |

For completeness, before simplifying the first coefficient it is

```math
Bh+b\{w^*(r-1)+r-bB(1+f^*)+w^*\}-B(r-1).
```

Using $`z+1=w+bw^*+b-B`$ and
$`y+1=f+bf^*+b-bB`$ reduces this to the first table entry.
For the second and fourth entries use $`f+1=z+z^*+2`$ and
$`g+1=y+y^*+2`$. The third uses the same two first-step identities
in the opposite order. Substitution of $g=(b-1)bB+bw$ verifies the
required coefficients in rows two and four; rows one and three follow
immediately from the displayed $j,s$. This proves all four identities.

## 4. Lift B: all intermediate block and coefficient formulas

Here $r=b^4B^2$ and $T=r-b^2B$. Use the same block-value names as
in Section 3, now for lift B:

| Block | Value | Fixed-width reversal |
| --- | --- | --- |
| $H_W$ | $h=(b^4B-b^2)w+b^2B-1$ | $`r-b^2B(1+w^*)+w^*`$ |
| $H_Z$ | $j=(b^3B-b)(z+1)$ | $`b^3B^2-b^2Bz^*-bB+z^*`$ |
| $H_F$ | $q=(b^3B-b)f+b^2B-1$ | $`r-b^2B(1+f^*)+f^*`$ |
| $H_Y$ | $s=(b^2B-1)(y+1)$ | $`r-b^2B(1+y^*)+y^*`$ |

The terminal zero of $H_Z$ is retained. Its reversed value need not
have a nonzero leading digit; its width remains $L$ in (3).

Again substitute into (3). The coefficient reductions are:

| Equation | Coefficient after using (1) | Required coefficient |
| ---: | --- | --- |
| 1 | $T(z+1)$ | $bB j$ |
| 2 | $Tf+b^3B^2-bB$ | $bB q$ |
| 3 | $T(y+1)$ | $b^2B s$ |
| 4 | $T(g+1)$ | $(b-1)bB(r-1)+bB h$ |

The equalities use
$T=bB(b^3B-b)=b^2B(b^2B-1)$ and (4). For the last row, expanding
the required expression gives

```math
(b-1)bBr+b^5B^2w-b^3Bw+b^3B^2-b^2B,
```

which is exactly $(r-b^2B)((b-1)bB+bw+1)=T(g+1)$.
This proves the second lift for every $n$, completing the theorem.

### 4.1. Arbitrary palindromes in the two block symbols

Fix the original chain and form its two sets of phase blocks. Let
$`s_1\cdots s_m`$ be any palindrome over A and B, including the empty
word. For each phase, concatenate the blocks with those symbols and
then append its original tail. The resulting four words again satisfy
the exact core return.

To prove this without another carry search, put $L_A=2\ell+3$,
$L_B=2\ell+4$, and $`N=\sum_jL_{s_j}`$. Define

```math
S_e=\sum_{j:s_j=e} b^{\sum_{i>j}L_{s_i}},\qquad e\in\{A,B\}.
```

Telescoping gives

```math
b^N=1+(b^{L_A}-1)S_A+(b^{L_B}-1)S_B. \qquad\text{(7)}
```

For a phase with original tail value $c$ and width $a$, and block
values $`h_A,h_B`$, its new value is
$`c+b^a(h_AS_A+h_BS_B)`$. Reversing the block sequence reverses its
symbol order. Since the symbol sequence is a palindrome, the order is
unchanged. Therefore its reversed value is

```math
R_a(c)+\sum_{e\in\{A,B\}}
\bigl(R_a(c)(b^{L_e}-1)+R_{L_e}(h_e)\bigr)S_e. \qquad\text{(8)}
```

Each core equation now has a constant term and one coefficient for
each of $`S_A,S_B`$. The constant is (1), and the two coefficients are
exactly the separately proved lift-A and lift-B coefficients. Thus the
mixed construction follows. No algebraic independence of $`S_A,S_B`$
is required: their coefficients vanish individually. This proves a
language of returning cores, including all pure repetitions in (2).
It does not assert that palindromicity of the symbol sequence is a
necessary condition for every possible accidental acceptance.

## 5. How the positive structure was found

The [earlier pumping catalogue](core-base-carry-pumping.md) examined
carry cycles already visible in short symbolic witnesses. Its 129
templates cannot generate infinitely many distinct bases. That result
does not prevent new complete-state loops at a fixed accepting base.

A directed search starting at the known base-1286 initial state

```text
(322,643,1,0,0,1,1,1,1,0)
```

found a 17-edge return after discovering 713 states. The high labels
formed $W0\overline F M$. Recognizing the existing base-26 block as
the same expression suggested lift A. The second base-26 block then
suggested lift B. The proofs above replace these observations with
identities valid for every returning core.

The reproducible artifact saves this finite loop and every edge. The
search stops at a positive witness; it is not a complete base-1286
graph and is not used to infer an all-base statement. No wider symbolic
core-width enumeration was needed.

## 6. Explicit base-1286 families and independent parameters

Use the original chain in the
[base-1286 shell proof](base1286-shell-family.md), beginning with

```text
W = [322,722,20,528,20,722,322].
```

The two core blocks are

```text
H_A = [322,722,20,528,20,722,322,0,
       642,481,1087,189,188,1086,482,642,1285]

H_B = [322,722,20,528,20,722,322,0,0,
       963,563,1265,757,1265,563,963,1285,1285].
```

Thus $H_A^nW$ has width $17n+7$, and $H_B^nW$ has width $18n+7$.
More generally, expand any palindrome in A and B using these two
blocks and append $W$. A symbol word with $a$ copies of A and $c$
copies of B gives a returning core of width $17a+18c+7$.
All four phase blocks are recorded explicitly in the result file.
For either lifted core $W_n$, use the same outer words $U,V,P,Q$
as the base-1286 proof, and set

```math
A_{k,n}=U\,1285^k\,W_n\,0^k\,V,
\qquad n\ge0,\quad k\ge1. \qquad\text{(5)}
```

The outer-shell theorem and the two proved core identities give

```math
T_{1286}^4(A_{k,n})=A_{k+1,n}. \qquad\text{(6)}
```

The intervening words use $`Z_n,F_n,Y_n`$ from (2). Even phases have
endpoint digits $(1,1283)$ and odd phases have $(1285,1284)$. Each pair
is unequal, for every $n,k$, so every phase is nonpalindromic. Induction
in (6) proves both infinite Lychrel families. The $k=1$ seeds have
widths $2416+17n$ and $2416+18n$ respectively.

The two parameters in each family are independent in the literal
injective sense. After the fixed prefix $U$, count the consecutive
maximum digits 1285. The next digit is the first core digit 322, so
this count recovers $k$ exactly. Remove the known prefix and suffix
and the two length-$`k`$ runs. The remaining core width then recovers
$n$ as $(d-7)/17$ in family A or $(d-7)/18$ in family B. Thus two
different pairs $(k,n)$ in either family give different integers.
This is an injectivity statement about the parametrized seeds, not
a claim that their future numerical orbits never meet.

The mixed-block construction is also uniquely encoded. The two blocks
share the first eight digits $W0$, but their next digits are 642 and 0,
respectively. Neither is a prefix of the other. Once $k$ is recovered,
read successive blocks with this distinction until the final seven-digit
tail $W$ remains. This recovers the entire block-symbol palindrome.

Changing $n$ is not just the existing maximum-digit/zero padding:
every lifted core starts and ends with digit 322. A stronger comparison
excludes exact parameter-rescaled, phase-rotated equality with the
original shell tail whenever $n\ge1$. For even phases, the invariant
used in the [base-26 loop analysis](base26-core-loops.md) reduces to

```math
J(w,\ell)=\frac{(b^\ell-w)^2}{b^\ell}.
```

The original two even cores have widths seven and eight, hence
$`J<b^8`$. A lifted core of width $d\ge24$ begins with digit 322,
so $`w_n<323b^{d-1}`$ and

```math
J(w_n,d)>963^2b^{d-2}>b^8.
```

The odd phases have a negative constant polynomial coefficient, while
the even phases have the positive constant $\mathrm{val}(V)$;
positive parameter rescaling cannot change that sign. Thus no original
phase matches the new even phase under such a rescaling. This comparison
concerns exact polynomial tails, not disjointness of individual numerical
orbits or pairwise inequivalence between every lifted core.

## 7. Validation and scope

Run

```bash
python3 scripts/certify_universal_core_lifts.py
```

The [script](../scripts/certify_universal_core_lifts.py) and
[result record](../results/universal_core_lifts.json) provide:

- eight all-base coefficient checks in a free integer polynomial ring,
  eliminating $`z,f,y,y^*`$ with (1), with no sampled base or exponent;
- 520 separate constant/coefficient comparisons using the actual block
  words of all 65 stored source paths across bases
  $2,26,50,146,482,1286,34706$;
- 520 direct lifted-core checks at $n=0,1,2,7$, verifying both maps,
  each full intermediate word, and every width;
- 390 further mixed-block checks using `ABA`, `BAB`, `ABBA`, `AABAA`,
  `BAAAB`, and `ABBABBA` at every stored source path;
- 96 complete base-1286 shell transitions at
  $n=0,1,2,7$ and $k=1,2,5$, each checked both with ordinary integer
  reversal and the independent digit-array addition routine;
- the finite 17-edge loop that led to lift A, and explicit phase blocks
  for both base-1286 constructions.

The free-polynomial calculation checks the algebra of the unrestricted
theorem; it is not a theorem-prover kernel. Finite numerical checks audit
the word formulas and implementation. The infinitude statements use
Sections 1--4 and the established outer-shell identities.

Both lifts can be applied again to their own output, since the theorem
preserves every hypothesis. This gives further nested constructions at
the same base without another search. A returning core at a base without
a compatible outer shell, such as 482 or 34706, remains only a returning
core under this argument. The construction does not cross between bases,
classify all cores, or settle the decimal existence problem.
