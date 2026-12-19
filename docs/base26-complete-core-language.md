# The complete base-26 language of exact returning cores

The [all-width core automaton](core-return-automaton.md) has 80 reachable
states in base 26, of which exactly 18 can reach acceptance. This note
classifies every core satisfying its exact two-core-map return, including
all padding and both possible center parities. It extends the earlier
[two-loop construction](base26-core-loops.md), which described only a subset.

The number $c_\ell$ of accepted fixed-width cores has the generating function

$$
\boxed{\sum_{\ell\ge0}c_\ell x^\ell=\frac{x^3}{1-x-x^9}.}    \tag{1}
$$

The trimmed graph is one strongly connected component with 18 states and
24 edges. It has eight simple directed cycles: two self-loops, two
length-nine cycles, and four length-ten cycles. Complete folded and
unfolded grammars below characterize every accepted core. Extra internal
zero/maximum-digit runs produce families outside the earlier palindromic
block subset.

These statements concern only
$F_{26,\ell+1}(F_{26,\ell}(w))=25\cdot26^{\ell+1}+26w$, with
all intermediate width conditions. They do not classify arbitrary
reverse-and-add orbits or assert mathematical novelty.

## 1. The complete trimmed graph and its grammar

Number the 18 coaccessible states from 0 through 17 in lexicographic
order of their ten-field state tuples. The full tuples and every edge
are preserved in
[`results/base26_complete_core_language.json`](../results/base26_complete_core_language.json).
The state convention is unchanged from the core automaton proof.

For each state $s$, define an inner-word language $K_s$. An ordinary
edge labeled $(x,\bar x)$ from $s$ to $t$ contributes
$\bar x K_t x$. An odd-accepting state contributes the empty word
$\varepsilon$. An even-accepting edge contributes its single central
digit, instead of duplicating that digit. An edge that can terminate
at an even center remains available as an ordinary edge too.

The entire graph becomes the following grammar. Digits are literal
base-26 symbols; spaces only separate concatenated factors.

```text
K_0  = P K_1 0 | P K_10 D
K_1  = P K_1 0 | P K_3 7 | P K_10 D
K_2  = 7 K_17 P
K_3  = 6 K_11 E
K_4  = A K_8 C
K_5  = 9 | 9 K_4 9
K_6  = epsilon | B K_15 J
K_7  = C K_5 A
K_8  = C K_1 0
K_9  = D K_16 P
K_10 = D K_12 F
K_11 = epsilon | E K_2 6
K_12 = G | G K_13 G
K_13 = F K_9 D
K_14 = J K_6 B
K_15 = I K_0 0
K_16 = 0 K_7 C | 0 K_14 I | 0 K_16 P
K_17 = 0 K_7 C | 0 K_16 P
```

There are exactly three coaccessible initial states, with previously
emitted low digits 0, 7, and `D`. Thus the full core language is

$$
\mathcal T=K_1\,0\ \cup\ K_3\,7\ \cup\ K_{10}\,D.          \tag{2}
$$

There are precisely four ways to stop: the odd centers at states 6 and
11, and the even-center edges $5\to4$ and $12\to13$. No other state or
edge in the trimmed graph accepts.

### Why this grammar is complete

Every valid core yields its unique four sets of arithmetic carries, and
therefore a unique initial state and accepting path in the full automaton.
Every state before termination must have a route to acceptance. Both
even-center accepting edges also have coaccessible target states in this
particular graph; the script checks this before trimming. Removing the
other 62 reachable states therefore loses no valid core. Each remaining
path corresponds exactly to one grammar derivation under the unfolding
rule above. Conversely, every derivation supplies an accepting path, so
the core-automaton proof gives the return identity and every width bound.

Uniqueness of the arithmetic carries also makes this grammar unambiguous
from the start language (2): counting accepted paths counts distinct cores.
The alphabet of folded digit pairs has a regular path language. The
displayed unfolded grammar is linear context-free; no regularity claim
for the ordinary digit-word language is needed or inferred from (1).

## 2. A compressed recursive construction

The full graph can be reduced to four languages without losing information.
Define literal words

```text
a = 0C9AC       b = 0JBI       c = 6E7       d = DGFD
```

Let $X=K_3 7$, $Y=K_{10}D$, and $R=K_{16}$. Thus $X$ consists of
cores ending in 7, and $Y$ consists of those ending in `D`; $R$ is an
auxiliary inner-word language rather than a core language. Eliminating
the deterministic paths in Section 1 gives

$$
\begin{aligned}
\mathcal T={}&X\ \cup\ Y\ \cup\ P\mathcal T0,\\
Y={}&d\ \cup\ dRPd,\\
X={}&c\ \cup\ caPc\ \cup\ caP\mathcal T aPc
                         \ \cup\ c0RPPc,\\
R={}&a\ \cup\ b\ \cup\ 0RP\ \cup\ aP\mathcal T a
                         \ \cup\ bPYb\ \cup\ bPP\mathcal T0b.
                                                               \tag{3}
\end{aligned}
$$

These are least fixed-point language equations: start with the displayed
constant words and apply the productions finitely many times. Every
recursive occurrence increases word length, so they also give an exact
enumerator in increasing width.

For example, the path through states $7,5,4,8$ gives

$$
K_7=C9A\ \cup\ C9AC K_1 0C9A.
$$

Equation (2) and the production for $K_1$ imply $K_1=P\mathcal T$.
Substituting these into the productions for $K_{17}$ and $K_3$ gives
the equation for $X$. The production for $K_{10}$ reduces to
$DG F\cup DGFD K_{16}PDGF$, yielding $Y$ after appending its final
`D`. Following the second branch of $K_{16}$ through states
$14,6,15,0$ gives the two $bP\cdots b$ terms of $R$.
These eliminations justify (3) algebraically, independently of a bounded
word comparison.

### Leading zeros and exact padding

Although the core automaton permits leading zeros in its input domain,
none of the accepted base-26 cores has one. The first edge from initial
state 1 emits leading `P`; from state 3 it emits 6; from state 10 it emits
`D`. None of the initial states accepts without an edge.

Every accepted core ending in zero has the form $PW0$, where $W$ is
another accepted core. This is the third production of $\mathcal T$.
Thus each accepted core has a unique decomposition

$$
P^j V0^j,\qquad j\ge0,\quad V\in X\cup Y.                   \tag{4}
$$

The padding is significant in the fixed-width core equations, even though
it can be absorbed into the outer-shell parameter. It is retained in all
counts in (1). Removing it from the counting problem would change the
answer to the language $X\cup Y$.

## 3. All simple cycles, including those outside the first two-loop subset

A simple directed cycle visits no vertex twice except to close. Up to
rotation, all eight such cycles in the trimmed graph are:

| Length | State sequence, closing back to the first state |
| ---: | --- |
| 1 | `1` |
| 1 | `16` |
| 9 | `1,3,11,2,17,7,5,4,8` |
| 9 | `0,10,12,13,9,16,14,6,15` |
| 10 | `0,1,3,11,2,17,16,14,6,15` |
| 10 | `0,1,10,12,13,9,16,14,6,15` |
| 10 | `1,3,11,2,17,16,7,5,4,8` |
| 10 | `1,10,12,13,9,16,7,5,4,8` |

The previous loops $A,B$ are the first length-nine cycle and the first
length-ten cycle in this table, rotated to start at initial state 3.
The other cycles and both self-loops remain necessary to describe the
complete language. A closed walk can revisit states and mix these cycles;
listing simple cycles is not a claim that each yields a different numerical
mechanism. All 18 vertices lie in one strongly connected component, so
there are no inaccessible extra components or separate accepting basins
within the trimmed graph.

The graph script exhausts every simple cycle by choosing its least-index
vertex as start and visiting only larger unvisited vertices until closing.
Every simple cycle has exactly one such representation. Together with the
explicit adjacency list, this is a finite exhaustive cycle certificate.

## 4. New internal-run families beyond the palindromic A/B blocks

The self-loop $R\to0RP$ permits arbitrarily long internal paired runs.
For every $m\ge0$, (3) gives the cores

$$
\begin{aligned}
V_m&=6E7\,0^{m+1}\,C9AC\,P^{m+1}\,6E7,
       &&|V_m|=12+2m,\\
W_m&=6E7\,0^{m+2}\,JBI\,P^{m+2}\,6E7,
       &&|W_m|=13+2m.                                     \tag{5}
\end{aligned}
$$

For $V_0$ use the constant production $X\supset caPc$. For $m\ge1$,
use $X\supset c0RPPc$, repeat $R\to0RP$ exactly $m-1$ times,
and terminate at $R=a$. For $W_m$, use the same $X$ production,
repeat the loop $m$ times, and terminate at $R=b$.

The first instances reproduce the earlier width-12 and width-13 cores.
The next instances are

```text
V_1 = 6E700C9ACPP6E7       (width 14)
W_1 = 6E7000JBIPPP6E7     (width 15)
```

For $m\ge1$, these cannot be a nonempty concatenation of the earlier
blocks `6E70C9ACP` and `6E700JBIPP` followed by `6E7`: their initial
digits match neither permitted first block. They also cannot arise by
outer padding, because they start with 6 and end with 7. Thus the earlier
palindromic block language was a strict subset.

The core parameter $m$ is independent of the shell parameter $k$. By the
established outer-shell proof, every core in (3), including (5), gives
$T_{26}^4(A_k(W))=A_{k+1}(W)$ with unequal endpoint digits in every
phase, for all $k\ge1$.

## 5. Deriving the exact generating function

Use the same symbols $T,X,Y,R$ for ordinary generating functions by word
length. Since the grammar is unambiguous, (3) implies

$$
\begin{aligned}
(1-x^2)T&=X+Y,\\
Y&=x^4+x^9R,\\
X&=x^3+x^{12}+x^{18}T+x^9R,\\
R&=x^4+x^5+x^2R+2x^{11}T+x^9Y.                            \tag{6}
\end{aligned}
$$

Put $D=1-x^2-x^{18}$ and $A=x^3+x^4+x^{12}$. Eliminating $X,Y$ gives

$$
DT=A+2x^9R,\qquad DR=xA+2x^{11}T.
$$

Subtracting $x$ times the first identity from the second gives
$(D+2x^{10})(R-xT)=0$. Its first factor has constant coefficient one
and is invertible as a formal power series. Thus $R=xT$, and

$$
T=\frac{x^3+x^4+x^{12}}{1-x^2-2x^{10}-x^{18}}
 =\frac{x^3(1+x+x^9)}{(1-x-x^9)(1+x+x^9)}
 =\frac{x^3}{1-x-x^9}.                                   \tag{7}
$$

No generating function is inferred from a finite list of counts here.
It follows from the necessary-and-sufficient grammar.

### 5.1 A separate 18-state polynomial identity certificate

For each inner language $K_s$, let its generating function be
$N_s(x)/(1-x-x^9)$. The following numerators solve all graph equations:

| State pair | Numerator $N_s(x)$ |
| --- | --- |
| 0, 17 | $x^5$ |
| 1, 16 | $x^4$ |
| 2, 15 | $x^7$ |
| 3, 14 | $x^2(1-x)$ |
| 4, 13 | $x^8$ |
| 5, 12 | $x(1-x)$ |
| 6, 11 | $1-x$ |
| 7, 10 | $x^3(1-x)$ |
| 8, 9 | $x^6$ |

For each state, the checker verifies the polynomial identity

$$
N_s=[s\text{ accepts odd}](1-x-x^9)
    +e_s x(1-x-x^9)+x^2\sum_{s\to t}N_t,                  \tag{8}
$$

where $e_s$ is its number of even-center accepting edges, and every
ordinary edge is included in the sum. Ordinary edges increase length by
two, so these formal-power-series equations have a unique solution.
The initial combination is $x(N_1+N_3+N_{10})=x^3$, independently
recovering (1) directly from the full graph.

### 5.2 Counts and closed form

For $\ell\ge3$,

$$
c_\ell=\sum_{j=0}^{\lfloor(\ell-3)/9\rfloor}
           {\ell-3-8j\choose j};                          \tag{9}
$$

the earlier counts are zero. This follows by expanding
$1/(1-x-x^9)$ as sequences of weights one and nine; it is a counting
identity, not an assertion that the digit cores themselves are formed by
free concatenation of two fixed words. Equivalently,
$c_\ell=[\ell=3]+c_{\ell-1}+c_{\ell-9}$, with negative indices zero.

| Width | 3--11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Number of cores | 1 each | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 15 | 19 | 24 |

## 6. Quotienting by core steps and shell padding

The core map commutes with exact shell padding:

$$
F(PW0)=PF(W)0.                                             \tag{10}
$$

Indeed if the original first central word is $Z$, the padded input's
central word is $0ZP$, and reversing it gives the stated output.
All widths are retained. Consequently a returning core remains returning
after one application of $F$, and $F^2(W)=PW0$ on this language.

Within any fixed width, $F$ is injective: equal images imply equal second
images, hence equal padded original cores. The initial carry conditions
show that a core in $X$, ending in 7, has image ending in `D`; thus
$F(X)\subseteq Y$. From (6)--(7),

$$
X=(1-x)T=x^3+x^9T,\qquad Y=xX.                             \tag{11}
$$

Equality of the finite per-width counts and injectivity prove
$F:X\to Y$ is a bijection. Combining this with (4) and (10), every
returning core has a unique representation $F^j(V)$ for $j\ge0$ and
$V\in X$. Thus $X$ supplies one representative for each orbit under
core stepping and the resulting shell padding. The full count includes
all such representatives and all their successors:

$$
T=\frac{X}{1-x}.
$$

The number of representatives at width $\ell$ is
$c_\ell-c_{\ell-1}=[\ell=3]+c_{\ell-9}$. In particular, the
new width-14 and width-15 cores in (5) are additional representatives,
not later core steps or shell padding of earlier representatives.

### Distinct representatives and exact polynomial tail equivalence

All $X$ cores start with 6, and all $Y$ cores start with `D` (value 13).
For an even shell phase, the invariant used in the earlier loop note is

$$
J(w,\ell)=\frac{(26^\ell-w)^2}{26^\ell}.
$$

For every core in $X\cup Y$,

$$
12^2\,26^{\ell-2}<J(w,\ell)\le20^2\,26^{\ell-2}.          \tag{12}
$$

These intervals are disjoint for distinct integer widths, since
$26\cdot12^2>20^2$. At a fixed width, $J$ determines $w$ uniquely
because $0<w<26^\ell$. Therefore an exact positive parameter scaling
can match two even shell phases only if their core words are identical.
The odd phases have a different, negative constant coefficient and
cannot match an even phase. Distinct representatives in $X$ consequently
give inequivalent full tails under exact polynomial parameter scaling
and phase rotation. This remains a statement about family identities;
it does not prove that individual numerical orbits never meet or that
the constructions are absent from existing literature.

## 7. Reproduction and validation

Run

```bash
python3 scripts/base26_complete_core_language.py
```

The script checks strong connectivity from all 18 vertices, enumerates all
eight simple cycles, and verifies the 18 rational-function identities as
exact integer polynomial equalities. Graph path counts agree with (9)
through width 200. The full graph grammar and independently implemented
compressed grammar give identical word sets through width 40: all 3,020
distinct cores satisfy the original integer core equations. The script
also checks $F:X\to Y$ on these finite sets.

A separate scalar enumeration tests all 475,254 fixed-width values of
widths one through four, including leading zeros, and agrees with the
counts. The internal-run families (5) are checked at
$m=0,1,2,3,10,100$. All results, graph data, example words through width
23, and count tables are saved in the linked artifact.

Finite arithmetic checks audit implementation. Completeness and arbitrary
width follow from the full graph grammar, its carry equivalence, and the
formal generating-function identities above.
