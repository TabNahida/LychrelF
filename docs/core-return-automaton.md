# A folded finite-state decision procedure for exact core returns

The two-step core map in [the base-26 analysis](base26-core-analysis.md)
admits an exact finite-state test for the return

$$
F_{b,\ell+1}(F_{b,\ell}(w))=(b-1)b^{\ell+1}+bw.                 \tag{1}
$$

The test covers **every fixed core width $\ell\ge1$** for each chosen
base. It reads the core from its two ends toward the center. A state
contains two digits and eight binary carries, so there are at most
$256b^2$ states, independently of $\ell$.

Complete reachable graphs for bases 2 through 36 admit (1) exactly in
bases **2, 18, and 26**, with minimum core widths 2, 18, and 3,
respectively. In particular, the compatible outer shells found in bases
14, 20, 24, and 36 cannot be completed by this exact four-reverse-add-step
return, at any core width. Longer core cycles and other shell structures
remain open directions. Base 18 has returning cores but lacks the
specified outer shell, so it does not supply a Lychrel construction here.

This note proves the equivalence between the finite-state conditions and
the integer equations. The saved complete graphs and an independent
checker give computational certificates for the stated base range. This
is not a formal theorem-prover development, and no novelty claim is made.

## 1. Domain and four intermediate equations

Fix an integer base $b\ge2$. Let $R_j$ denote reversal of exactly $j$
base-$b$ digits, retaining leading and terminal zeros. A core $w$ is any
integer $0\le w<b^\ell$, including those whose width-$\ell$ representation
starts with zero. Define

$$
\begin{aligned}
z&=w+bR_\ell(w)+(b-1)-b^\ell,\\
f&=z+R_{\ell+1}(z)+1,\\
y&=f+bR_{\ell+1}(f)+(b-1)-b^{\ell+1},\\
g&=y+R_{\ell+2}(y)+1.                                        \tag{2}
\end{aligned}
$$

Both core-map applications must be defined:

$$
0\le z,f<b^{\ell+1},\qquad 0\le y,g<b^{\ell+2}.               \tag{3}
$$

The desired final width-$(\ell+2)$ word is $(b-1)W0$, where $W$
is the original width-$\ell$ core. Its value is precisely the right side
of (1). Merely finding the numerical equality while dropping a width
condition would not justify either core-map transition.

The omitted empty core can be disposed of directly. At $\ell=0,w=0$,
the first map has $z=b-2$ and $f=2b-3$. For $b\ge3$, this already
violates $f<b$. For $b=2$, the first image is $f=1$, but the second
map has $y=2,g=4$, violating $g<2^2$. Thus no empty core supplies
the return, and restricting the automaton to positive widths loses no
solution of this architecture.

Use least-significant-first digit subscripts throughout this note:
$w_0,\ldots,w_{\ell-1}$; $z_i,f_i$ for $0\le i\le\ell$;
and $y_i,g_i$ for $0\le i\le\ell+1$. For column bookkeeping set
$w_\ell=0$. Every genuine digit lies in $\{0,\ldots,b-1\}$.

## 2. Carry equations, including the exceptional ends

Four binary carry sequences, denoted $c,d,e,h$, express (2).
The central subtraction in the first and third equations is handled
explicitly at the highest column; it does not require an unbounded
signed carry.

### 2.1. Forming $z$

The least column contains $w_0+b-1$. The shifted reversal contributes
$w_{\ell-i}$ at interior column $i$, and $w_0$ at column $\ell$.
Consequently

$$
\begin{aligned}
z_0&=w_0+b-1-bc_1,\\
z_i&=w_i+w_{\ell-i}+c_i-bc_{i+1},\quad 1\le i\le\ell-1,\\
z_\ell&=w_0+c_\ell-1.                                      \tag{4}
\end{aligned}
$$

Here $c_1,\ldots,c_\ell\in\{0,1\}$. The last expression must be a
digit: a negative top value would violate $z\ge0$. All interior raw
sums are at most $2b-1$, so ordinary carries are binary. Formula (4)
also applies at $\ell=1$, with an empty interior range and the same
carry $c_1$ at both ends.

### 2.2. Forming $f$

The extra one is an initial carry. With $d_0=1$ and
$d_{\ell+1}=0$,

$$
f_i=z_i+z_{\ell-i}+d_i-bd_{i+1},\qquad 0\le i\le\ell.        \tag{5}
$$

The terminal zero carry is exactly the upper width constraint on $f$.
All $d_i$ are binary by the same raw-sum bound.

### 2.3. Forming $y$

Applying (4) to the width-$(\ell+1)$ word $f$ gives

$$
\begin{aligned}
y_0&=f_0+b-1-be_1,\\
y_i&=f_i+f_{\ell+1-i}+e_i-be_{i+1},\quad 1\le i\le\ell,\\
y_{\ell+1}&=f_0+e_{\ell+1}-1.                               \tag{6}
\end{aligned}
$$

Again $e_1,\ldots,e_{\ell+1}$ are binary, and both exceptional end
expressions must be legal digits.

### 2.4. Forming $g$ and prescribing its target digits

With $h_0=1$ and $h_{\ell+2}=0$,

$$
g_i=y_i+y_{\ell+1-i}+h_i-bh_{i+1},\qquad0\le i\le\ell+1.    \tag{7}
$$

The target specifies

$$
g_0=0,\qquad g_i=w_{i-1}\ (1\le i\le\ell),
\qquad g_{\ell+1}=b-1.                                    \tag{8}
$$

Equations (4)--(8), with all their digit and carry ranges, are necessary
and sufficient for (1)--(3). For sufficiency, summing each column
identity with its base-$b$ place value cancels all internal carries.
The two explicit top subtractions give exactly the terms in (2).

## 3. Initialization at the two outermost columns

First process columns zero and the corresponding highest columns of
all four equations. Choose $x=w_0$ and binary values
$c_R=c_\ell$, $d_R=d_\ell$, and $e_R=e_{\ell+1}$. Compute

$$
\begin{aligned}
x+b-1&=bc_L+z_L,\quad 0\le z_L<b,\\
z_R&=x+c_R-1,\\
z_L+z_R+1&=bd_L+f_L,\quad 0\le f_L<b,\\
f_R&=z_L+z_R+d_R,\\
f_L+b-1&=be_L+y_L,\quad 0\le y_L<b,\\
y_R&=f_L+e_R-1.                                             \tag{9}
\end{aligned}
$$

Reject unless $z_R,f_R,y_R$ are also digits. These expressions are the
exceptional top formulas and the terminal zero carry of (5).

The two outer target digits of $g$ require, for $S=y_L+y_R$,

$$
S+1=bh_1,\qquad S+h_{\ell+1}=b-1.
$$

Because $0\le S\le2b-2$ and both carries are binary, the first equation
forces $h_1=1$ and $S=b-1$. The second then forces
$h_{\ell+1}=0$. Thus initialization accepts exactly when

$$
y_L+y_R=b-1.                                                \tag{10}
$$

The resulting initial state is

$$
(x,f_R,c_L,c_R,d_L,d_R,e_L,e_R,1,0).                         \tag{11}
$$

Some independently chosen left and right carries will refer to the same
actual carry at a short width. The center tests below impose those
equalities; imposing them at initialization for every width would
incorrectly eliminate longer cores.

## 4. The ordinary inward transition

Before ordinary stage $i\ge1$, a state is

$$
s=(p,t,c_L,c_R,d_L,d_R,e_L,e_R,h_L,h_R).                      \tag{12}
$$

Its indices are

| State field | Meaning before stage $i$ |
| --- | --- |
| $p$ | $w_{i-1}$ |
| $t$ | $f_{\ell+1-i}$ |
| $c_L,c_R$ | $c_i,c_{\ell+1-i}$ |
| $d_L,d_R$ | $d_i,d_{\ell+1-i}$ |
| $e_L,e_R$ | $e_i,e_{\ell+2-i}$ |
| $h_L,h_R$ | $h_i,h_{\ell+2-i}$ |

The two digit fields retain the one-column offsets between the four
equations. No part of the already processed word needs to be stored.

Choose digits $x=w_i$ and $\bar x=w_{\ell-i}$ and eight new binary
carries, marked by primes. A legal transition satisfies

$$
\begin{aligned}
z_L&=x+\bar x+c_L-bc'_L,&
z_R&=x+\bar x+c'_R-bc_R,\\
f_L&=z_L+z_R+d_L-bd'_L,&
f_R&=z_L+z_R+d'_R-bd_R,\\
y_L&=f_L+t+e_L-be'_L,&
y_R&=f_L+t+e'_R-be_R,\\
p&=y_L+y_R+h_L-bh'_L,&
\bar x&=y_L+y_R+h'_R-bh_R.                                 \tag{13}
\end{aligned}
$$

All six new $z,f,y$ values must be digits. The new state is

$$
s'=(x,f_R,c'_L,c'_R,d'_L,d'_R,e'_L,e'_R,h'_L,h'_R),          \tag{14}
$$

and the edge records $(x,\bar x)$. The $y$ pair uses $f_L+t$, rather
than $f_L+f_R$: the reflection in (6) is displaced by one column from
the reflection in (5). Keeping $t$ in the state is essential.

The complete state space is contained in

$$
\{0,\ldots,b-1\}^2\times\{0,1\}^8,
$$

and has size at most $256b^2$. Breadth-first traversal from all initial
states therefore terminates, whether or not accepting cores exist.

### 4.1. Two independent ways to enumerate an edge set

The generator solves the last two equations of (13) first. For each
$h'_L,h'_R$ it computes the sum $S=y_L+y_R$ and the digit $\bar x$,
then loops through $x$ and the remaining choices of right carry.
Ordinary division with remainder fixes each left carry.

The independent checker instead enumerates all $2^8$ new carry
assignments. It computes

$$
S=p-h_L+bh'_L,\qquad \bar x=S+h'_R-bh_R.
$$

Eliminating $z,f,y$ from (13) gives

$$
\begin{aligned}
4x={}&S-2\bigl(2\bar x+c_L+c'_R-b(c'_L+c_R)
                    +d_L-bd'_L+t\bigr)\\
    &-e_L-e'_R+b(e'_L+e_R).                                 \tag{15}
\end{aligned}
$$

An integer quotient in the digit range proposes a single $x$; the checker
then verifies every digit bound and every equation of (13) directly.
This reverses the generator's enumeration order and gives a separate
exhaustive reconstruction of each saved edge set.

## 5. Meeting at the center

Different lengths have different carry identifications. Treating an
arbitrary repeated graph state as a completed word would be unsound.
There are two precise ways to terminate.

### 5.1. Odd core width: acceptance on a state

For $\ell=2r+1$, initialization followed by $r$ ordinary transitions
has processed all $w,z,f$ digits. Their carry fronts meet exactly when

$$
c_L=c_R,\qquad d_L=d_R.                                    \tag{16}
$$

One central $y$ digit remains. The stored $t$ is the central input
digit of the $f$ pair in (6), so that digit must be

$$
Y=2t+e_L-be_R.
$$

The central target digit of $g$ is the stored $p$. Hence the exact
odd-center acceptance test is

$$
c_L=c_R,\quad d_L=d_R,\quad0\le Y<b,
\quad2Y+h_L-bh_R=p.                                        \tag{17}
$$

This is a property of a state. It also tests $\ell=1$ directly on the
initial states, with no ordinary transition.

### 5.2. Even core width: acceptance on an edge

For $\ell=2r$, where $r\ge1$, the $r$-th ordinary transition encounters
the same central $w,z,f$ positions from both sides. It may terminate
exactly when

$$
\begin{aligned}
x&=\bar x,\\
c'_L&=c_R,&c'_R&=c_L,\\
d'_L&=d_R,&d'_R&=d_L,\\
e'_L&=e'_R,&h'_L&=h'_R.                                    \tag{18}
\end{aligned}
$$

The crossed $c,d$ identities identify the two copies of the carries
around one central column; substituting them into (13) makes
$z_L=z_R$ and $f_L=f_R$. The $y,g$ words have even length, so their
two inner carry fronts simply meet. There is no further middle digit.

This is acceptance on a particular **edge**, because (18) uses both
its source and its target. An even-center edge remains an ordinary
edge when considering a longer word; stopping is optional.

## 6. Exactness and the all-width decision

**Necessity.** Given any solution of (1)--(3), its ordinary arithmetic
carries are uniquely determined. Reading the outer columns gives an
initial state from (9)--(11). Reading inward yields edges obeying (13),
and the actual central indices enforce (17) or (18). Thus every valid
core is accepted.

**Sufficiency.** Start with any initial state, follow finitely many legal
edges, and stop at an odd-accepting state or an even-accepting edge.
The edge labels reconstruct all $w$ digits. The digit formulas reconstruct
$z,f,y$ without a gap, and the center constraints identify every duplicated
digit or carry. Initialization and termination impose all remaining
boundary conditions. Equations (4)--(8) therefore hold at every column.
Their place-value sums prove (1)--(3). Thus every accepted core is valid.

For explicit reconstruction, start a low-side list with the initial
$w_0$ and append the $x$ of each edge; append each $\bar x$ to a
high-side list. The most-significant-first word is the high-side list
followed by the reversed low-side list. For an even termination, first
remove the final low-side digit, because the central digit was supplied
twice. This reconstruction is also used for saved witnesses.

These arguments give a bijection between core solutions and accepted
paths, with the initialization data included as part of a path. In
particular, counting accepted paths counts core words exactly.

If the complete reachable graph contains no accepting state or edge,
there is no solution at **any** width. For shortest widths, assign
distance zero to all initial states. An odd-accepting state at shortest
distance $r$ supplies width $2r+1$. An even-accepting edge whose source
has shortest distance $r$ supplies width $2r+2$. Taking their minimum
gives the globally minimum width within these equations.

The accepted **folded pair language** is regular: it is read in
outside-in order by this finite graph. Unfolding it requires reversing
one side of the accumulated labels. No claim is made that the ordinary
most-significant-first language of $W$ is regular; such unfolding does
not in general preserve regularity.

## 7. Complete graphs in bases 2 through 36

The complete records are in
[`results/core_return_automata_bases2_36.json`](../results/core_return_automata_bases2_36.json).
They retain every reachable state, every edge, the acceptance flags, and
whether each state can eventually reach acceptance. Representative
witnesses contain their full paths and their intermediate integer values.

| Base | Reachable states | Edges | States that can reach acceptance | Odd accepting states | Even accepting edges | Minimum width |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 128 | 170 | 62 | 8 | 8 | 2 |
| 14 | 27 | 27 | 0 | 0 | 0 | None |
| 18 | 916 | 1,066 | 102 | 2 | 2 | 18 |
| 20 | 8 | 8 | 0 | 0 | 0 | None |
| 24 | 8 | 8 | 0 | 0 | 0 | None |
| 26 | 80 | 86 | 18 | 2 | 2 | 3 |
| 36 | 8 | 8 | 0 | 0 | 0 | None |

Every other base in the integer interval $[2,36]$ also has no accepting
core. Across all 35 graphs there are 1,557 reachable states. The bound
on the **base range** is finite; there is no core-width cutoff.

Use the alphabet `0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ`. The shortest
cores are:

| Base | Width | Core word |
| --- | ---: | --- |
| 2 | 2 | `01` |
| 18 | 18 | `4AEDH7D4EE4D80ED95` |
| 26 | 3 | `6E7` |

The leading zero in the binary core is part of its width. Removing it
changes the fixed-width reversal and the map being tested.

Other saved base-26 witnesses include `DGFD` at width 4,
`6E70C9ACP6E7` at width 12, and `6E700JBIPP6E7` at width 13. The
base-18 graph also has the odd-width witness `9AC4AF6034206GB3CA9`
at width 19. These are representative accepting paths, not an enumeration
of all cores at those widths or a claim of distinct eventual Lychrel
families.

### 7.1. Combining the core and outer decisions

The independently derived [outer-shell automaton](outer-carry-language.md)
admits exactly bases $\{2,14,20,24,26,36\}$ in this range, with no
outer-width cutoff. The present core test admits exactly
$\{2,18,26\}$. Their intersection is

$$
\boxed{\{2,26\}.}
$$

Therefore only bases 2 and 26 can satisfy **both** these outer equations
and this exact two-core-map return, among bases 2 through 36, at arbitrary
outer and core widths. This classifies one four-step shell architecture;
it does not classify Lychrel numbers in those bases.

For base 26, the established outer endpoints are unequal in both shell
phases. Any accepted core therefore gives a nonpalindromic infinite
family via

$$
T_b^4(A_k(W))=A_k((b-1)W0)=A_{k+1}(W),\qquad k\ge1.
$$

For the established binary shell, the odd phase uses the second and
penultimate digits as its nonpalindrome witness, as explained in the
[binary core note](binary-core-dynamics.md). An arbitrary outer-shell
solution would still need its own such witnesses. Core return by itself
does not exclude a palindrome elsewhere in the full four-phase orbit.

## 8. Reproduction and independent validation

From the repository root, run

```bash
python3 scripts/core_return_automaton.py
python3 scripts/validate_core_return_automaton.py
```

The generator uses only exact integer arithmetic. The independent checker
imports none of its functions, reconstructs initial states by direct
enumeration of all eight carry bits, and reconstructs every edge using
(15). It rebuilds reachability and the states that can reach acceptance,
checks the center conditions, and independently verifies minimum widths
from graph distances.

The saved
[`validation record`](../results/core_return_automaton_validation.json)
reports:

- 35 independently reconstructed initial-state sets and complete graphs;
- 1,557 independently reconstructed ordinary transition sets;
- all three positive minimum widths independently recovered from graph distances;
- 987,947 direct integer core checks, in 120 comparisons of total counts;
- 24 representative witness paths checked against the original integer
  equations.

The direct enumeration covers all cores of widths 1 through 3 in every
base 2 through 36, extends through width 5 in bases 2 through 8, and
through width 4 in base 26. These finite arithmetic checks can detect
implementation and indexing errors. They are not the source of the
all-width conclusion: that comes from the necessary-and-sufficient
finite-state construction and exhaustion of its reachable states.

## 9. What the obstruction leaves open

The return tested here consists of exactly two defined applications of
$F$, with exactly one absorbed maximum/zero boundary pair. The negative
graphs do not exclude:

- more than two core-map applications before a return;
- returns with different net width growth or different shell offsets;
- trajectories that leave this core-map domain and later enter a different
  certified structure;
- other outer words, repeated blocks, or carry architectures;
- Lychrel numbers without a finite self-similarity certificate of this
  type.

The result changes the next experiment for bases 14, 20, 24, and 36:
increasing the core-width cutoff for the same identity cannot help.
Longer return periods or a changed architecture are necessary to progress
within a self-similarity approach. Base 18 provides a separate example
of why the two halves must be checked independently: its core arithmetic
closes, while its required outer arithmetic does not.
