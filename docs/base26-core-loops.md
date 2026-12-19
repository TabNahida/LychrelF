# Repeatable base-26 core loops with an independent core parameter

The [exact folded core automaton](core-return-automaton.md) contains two
repeatable loops that give explicit infinite sets of returning cores.
Define the base-26 digit blocks

```text
H_A = 6E70C9ACP       (width 9)
H_B = 6E700JBIPP      (width 10)
```

For every integer $n\ge0$, both

$$
W^{(A)}_n=H_A^n\,6E7,\qquad W^{(B)}_n=H_B^n\,6E7              \tag{1}
$$

satisfy the exact two-core-map return $F(F(W))=PW0$, where the single
digit `P` has value 25. The core widths are $9n+3$ and $10n+3$.
Together with the established base-26 outer shell, these give
nonpalindromic four-step families with **two independent parameters**:
core parameter $n\ge0$ and outer-shell parameter $k\ge1$.

The later [universal lift proof](universal-core-lifts.md) derives both
blocks and their palindromic mixtures for every returning core in every
base. This note retains their original base-26 discovery and derivation.

There is also a larger mixed-block construction: expand **any palindrome
over the block symbols** $A,B$ into $H_A,H_B$, then append `6E7`.
Every resulting word is a valid returning core. The palindrome condition
is on the block-symbol sequence, not on the resulting digit word.

These constructions use the known base-26 shell mechanism. The nonempty
block constructions fail exact parameter-rescaling/phase-rotation tail
equivalence with the stored `6E7` family, as proved below. This statement
does not establish mathematical novelty, classify all accepted cores, or
prove disjointness of individual numerical orbits.

## 1. Two finite graph certificates

States use the ordering

$$
(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R)
$$

from the automaton proof. The following states suffice for the construction:

| Label | State |
| --- | --- |
| 1 | `(7,13,1,0,0,1,1,1,1,0)` |
| 2 | `(14,16,0,0,1,1,1,1,0,0)` |
| 3 | `(6,15,0,1,1,0,1,1,0,0)` |
| 4 | `(25,13,1,0,0,1,1,1,0,1)` |
| 5 | `(12,0,0,0,0,1,1,0,0,1)` |
| 6 | `(10,19,0,0,1,1,0,1,1,0)` |
| 7 | `(9,11,0,0,1,1,1,1,0,0)` |
| 8 | `(12,18,0,0,1,0,1,0,0,1)` |
| 9 | `(0,25,0,1,1,0,0,1,1,0)` |
| 10 | `(25,0,1,0,0,1,1,0,0,1)` |
| 11 | `(18,12,0,1,1,0,0,0,0,1)` |
| 12 | `(11,9,1,1,0,0,0,0,1,1)` |
| 13 | `(19,10,1,0,0,1,0,0,1,1)` |
| 14 | `(0,12,0,1,1,0,0,0,1,0)` |

State 1 is an initial state with $w_0=7$. Edge labels below are
`low-core-digit/high-core-digit` in the base-26 alphabet.

```text
Loop A:
1 --E/6--> 2 --6/E--> 3 --P/7--> 4 --C/0--> 5
  --A/C--> 6 --9/9--> 7 --C/A--> 8 --0/C--> 9 --7/P--> 1

Loop B:
1 --E/6--> 2 --6/E--> 3 --P/7--> 4 --P/0--> 10
  --I/0--> 11 --B/J--> 12 --J/B--> 13 --0/I--> 14
  --0/P--> 9 --7/P--> 1
```

Substitution in the local column equations verifies each displayed edge.
The generator script also locates every edge in the complete saved graph.
Both loops return to exactly the same ten-field state, so they may be
repeated in any order without changing the remaining carry conditions.

Three center exits are available from state 1:

| Center choice | Exit | Acceptance type | Core with no preceding loop |
| --- | --- | --- | --- |
| Empty | First edge of either loop, stopping at state 2 | Odd center | `6E7` |
| $A$ | First six edges of loop A, stopping on `6 --9/9--> 7` | Even-center edge | `6E70C9ACP6E7` |
| $B$ | First six edges of loop B, stopping at state 12 | Odd center | `6E700JBIPP6E7` |

The odd/even distinction matters: the $A$ center duplicates one core digit
in its final edge, which is removed when unfolding. The $B$ exit accepts
on a state and removes no digit. These are precisely the center conditions
in the all-width automaton proof.

## 2. Unfolding the loops proves the word formulas

Read the loop's low labels in transition order and call their word $L$.
The high-label word is its corresponding $H$:

| Loop | $L$ | $H$ |
| --- | --- | --- |
| A | `E6PCA9C07` | `6E70C9ACP` |
| B | `E6PPIBJ007` | `6E700JBIPP` |

Writing $\operatorname{rev}(L)$ for reversal of these digit strings,
both satisfy the exact concatenation identity

$$
6E\,\operatorname{rev}(L)=H\,6E.                            \tag{2}
$$

Now traverse any sequence of full loops $i_1,\ldots,i_r$, where each
$i_j$ is $A$ or $B$, then take one center exit. Unfolding reads the
high labels in traversal order, the center, and the low labels in reverse
traversal order. Applying (2) repeatedly gives

$$
W=H_{i_1}\cdots H_{i_r}\,H_c\,
       H_{i_r}\cdots H_{i_1}\,6E7,                          \tag{3}
$$

where $H_c$ is empty, $H_A$, or $H_B$ according to the chosen center.
Every block-symbol palindrome has exactly this form. Since every path
is accepting, the automaton's necessity-and-sufficiency proof establishes
both intermediate width constraints and $F(F(W))=PW0$ for every word
in (3).

For the single-block families (1), use $r=\lfloor n/2\rfloor$ copies
of the chosen loop. If $n$ is even, take the empty center; if $n$ is odd,
take that loop's center exit. Thus one full loop adds two copies of its
block, and the center exit supplies the intervening odd case. There is no
bound on $n$ or on the number of loops in this proof.

The added blocks contain several different digits. They are not the
maximum/zero shell padding $PW0$, and the resulting core parameter is
independent of the shell parameter.

## 3. Explicit four-phase central words

For the family with block $H_A$, the successive central words are

$$
\begin{aligned}
W_n&=(6E70C9ACP)^n6E7,\\
Z_n&=(6KL6CMIMD)^n6KL6,\\
F(W_n)&=(DGFD0JBIP)^nDGFD,\\
Y_n&=(D373CJ54J)^nD373C,\\
F(F(W_n))&=P\,W_n\,0.                                      \tag{4}
\end{aligned}
$$

For the family with block $H_B$, they are

$$
\begin{aligned}
W_n&=(6E700JBIPP)^n6E7,\\
Z_n&=(6KL6PJ54J0)^n6KL6,\\
F(W_n)&=(DGFD0C9ACP)^nDGFD,\\
Y_n&=(D373CCMIMD)^nD373C,\\
F(F(W_n))&=P\,W_n\,0.                                      \tag{5}
\end{aligned}
$$

Here $Z_n$ is the first central value $z$ and $Y_n$ is the second
central value $y$ from the core-map equations. The terminal words have
widths 3, 4, 4, and 5 respectively. Each repeated block has width 9 in
(4), and width 10 in (5), so every displayed intermediate fits the required
width. The explicit formulas retain internal and terminal zero digits.

### 3.1. Independent geometric-sum verification

The intermediate patterns can also be proved without inferring an identity
from finite samples. Fix block length $L$, let $t=26^L$, and put

$$
S_n=1+t+\cdots+t^{n-1}=\frac{t^n-1}{t-1},\qquad S_0=0.
$$

If block $H$ has value $h$ and fixed tail $C$ has value $c$ and width
$a$, then

$$
\operatorname{val}(H^nC)=c+h26^aS_n.                         \tag{6}
$$

Its fixed-width reversal has value

$$
R_a(c)t^n+R_L(h)S_n
=R_a(c)+\bigl(R_a(c)(t-1)+R_L(h)\bigr)S_n.                   \tag{7}
$$

Every term in a core-map equation is consequently affine in $S_n$;
the subtraction $26^{a+Ln}$ is
$26^a+26^a(t-1)S_n$. Substitution of the four block/tail pairs in
(4) or (5) reduces the entire chain to equality of two integer
coefficients at each transition. The script checks all eight such
two-coefficient identities and saves their exact values. For the final
target, the coefficient pair is

$$
\bigl(25\cdot26^4+26\operatorname{val}(6E7),\;
       25\cdot26^4(t-1)+26^4\operatorname{val}(H)\bigr).
$$

This supplies a second all-$n$ arithmetic verification of (4)--(5).

## 4. Restoring the outer shell and its nonpalindrome witnesses

Use the established words

```text
U = 1N5ELA6C       V = D59ME5N
P = P2KB4FJD       Q = CJG5AK2O
```

The word symbol $P$ in this display denotes the entire prefix; the
maximum **digit** is also written `P` in the base-26 alphabet. For any
returning core $W$ in (3), define

$$
A_k(W)=U\,25^k\,W\,0^k\,V,\qquad k\ge1,                    \tag{8}
$$

where $25^k$ in this word notation means $k$ copies of digit 25.
The [outer-shell identities](base26-core-analysis.md) give

$$
\begin{aligned}
A_k(W)&\longrightarrow P\,0^{k-1}\,Z\,25^{k-1}\,Q\\
&\longrightarrow A_k(F(W))\\
&\longrightarrow P\,0^{k-1}\,Y\,25^{k-1}\,Q\\
&\longrightarrow A_{k+1}(W).                               \tag{9}
\end{aligned}
$$

Each arrow is one ordinary base-26 reverse-and-add operation. All even
phases start with `1` and end with `N`; all odd phases start with digit
`P` and end with `O`. They therefore cannot be palindromes. Inducting
on $k$ in (9) proves the entire infinite orbit for every core in (3).

For the two families in (1), $n$ can be chosen independently of $k$.
The proof is valid already at $k=1$, including empty odd-phase repeated
blocks. Increasing $n$ changes the returning core; increasing $k$ advances
along the four-step growing shell orbit for that fixed core.

## 5. Exact comparison with the stored base-26 tail

The empty block sequence reproduces the known `6E7` core. The question
for a nonempty sequence is whether the resulting polynomial family is
just an exact parameter rescaling and phase rotation of that reference.
This can be excluded uniformly for the subset (3).

Let $q=26^k$, $c=26^7$, and $u,v$ be the values of $U,V$.
For a width-$\ell$ core of value $w$, the even-phase polynomial is

$$
\mathcal A q^2+\mathcal Bq+\mathcal C,
\qquad
\mathcal A=(u+1)26^\ell c,\quad
\mathcal B=(w-26^\ell)c,\quad
\mathcal C=v>0.                                            \tag{10}
$$

The two quantities $\mathcal C$ and $\mathcal B^2/\mathcal A$ are
invariant under any positive parameter scaling $q\mapsto\lambda q$.
Both families have degree two, so a polynomial parameter composition
$q\mapsto26^tq^s$ could match them only with $s=1$.

The reference odd phases have negative constant
$\operatorname{val}(Q)-26^8=-106383366468$, and cannot match (10).
Its two even phases have cores `6E7` and `DGFD`, of widths 3 and 4.
After cancelling the common positive factor $c/(u+1)$ from
$\mathcal B^2/\mathcal A$, their invariants are

$$
J(w,\ell)=\frac{(26^\ell-w)^2}{26^\ell}<26^\ell\le26^4.     \tag{11}
$$

Every nonempty block sequence in (3) gives $\ell\ge12$ and a core
starting with digit 6. Hence

$$
w<7\cdot26^{\ell-1},\qquad
J(w,\ell)>19^2\cdot26^{\ell-2}>26^4.                        \tag{12}
$$

Equations (11)--(12) exclude matching either reference even phase. Thus
no phase rotation and exact parameter rescaling identifies the full tail
of a nonempty core construction with the stored `6E7` family. The invariant
also survives every whole-cycle parameter advance, so delaying the tail
comparison cannot change this conclusion.

This is a statement about these exact polynomial family identities. It is
not a literature novelty claim, an assertion of pairwise inequivalence
among all the nonempty cores, or a proof that two individual numerical
trajectories can never meet.

## 6. Saved certificates and finite checks

Run

```bash
python3 scripts/base26_core_loops.py
```

The artifact
[`results/base26_core_loop_families.json`](../results/base26_core_loop_families.json)
contains both full loop paths, the exact geometric-sum coefficient checks,
20 unfolded accepted-core samples, and 12 full certificates from the
existing polynomial orbit verifier. Sampled pure block counts include
$n=0,1,2,3,4,7,12,25,100$; mixed examples include `ABA`, `BAB`, and
`ABBA` in block-symbol notation.

For every sampled core, independent integer reversal checks both core-map
applications and all four full-word transitions at $k=1,2,5$, giving
240 full-shell digit transitions. The 12 polynomial certificates include
96 additional phase checks at their reported common-domain boundary and
one larger parameter. Every certificate closes in four steps with shell
parameter growth one and no symbolic prefix. The polynomial verifier uses
a conservative domain bound; the direct shell proof establishes the
stronger $k\ge1$ domain independently.

The finite checks audit arithmetic and implementation. The unrestricted
core parameter follows from the repeatable finite graph paths and, for
the two pure block families, the additional geometric-sum identities.
