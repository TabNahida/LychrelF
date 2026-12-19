# A finite automaton for outer-shell words at every width

The outer equations of [the base-26 core analysis](base26-core-analysis.md)
can be recognized by a finite automaton with at most $18b$ states for a fixed
base $b$. The bound does not depend on the number of digits. Consequently
outer-shell existence in this precise architecture is decidable at **all
widths**, rather than merely within a bounded enumeration.

This note derives the automaton and records a complete finite-state
classification for bases 2 through 36. Exactly bases 2, 14, 20, 24, 26, and
36 admit these outer shells. In each of those bases, all accepted prefixes
are a single shortest word followed by zero or more maximum digits.
In particular, the full base-26 outer language consists only of the already
known shell and its representation padding. Base 36 first appears at
prefix width 29 and was therefore absent from the earlier search through
width 12.

These statements concern the specified outer equations, **not** existence
of Lychrel numbers in the other bases. A suitable infinite core orbit is a
separate requirement. No novelty claim is made, and the finite-state
implementation is not a formal theorem-prover kernel.

The subsequent [arithmetic classification](outer-base-arithmetic.md)
solves the base-existence question for every integer base, proves that
the shortest-prefix-plus-padding description holds for every successful
base, and constructs an explicit infinite sequence of successful bases.
The finite automaton developed here remains the underlying proof model.

## 1. The exact architecture and a forced leading digit

Fix a base $b\ge2$, a prefix width $a\ge2$, and

$$
C=b^{a-1},\qquad D=b^a.
$$

The values $u,p$ represent canonical width-$a$ words $U,P$; the values
$v,t$ represent fixed-width words $V,Q$ of widths $a-1,a$, permitting
leading zeros in those suffix words. The outer equations are

$$
\begin{aligned}
p&=u+1+b\operatorname{rev}_{b,a-1}(v),\\
t&=v+\operatorname{rev}_{b,a}(u),\\
p+\operatorname{rev}_{b,a}(t)+1&=b(u+1),\\
\operatorname{rev}_{b,a}(p)+\operatorname{rev}_{b,a}(u)&=D.
\end{aligned}                                                    \tag{1}
$$

The domain is $C\le u,p<D$, $0\le v<C$, and $0\le t<D$.
As established by digit complementation in the preceding note,

$$
p=D+C-1-u.                                                       \tag{2}
$$

Substituting this into the third equation gives

$$
\operatorname{rev}_{b,a}(t)=(b+1)u+b-D-C.                         \tag{3}
$$

Its value is less than $D$, so

$$
u<\frac{2D+C-b}{b+1}<2C.
$$

Together with $u\ge C$, this proves that **every admissible $U$ starts
with digit one**. Equation (2) then proves that $P$ starts with $b-1$.
This conclusion is independent of the width or any finite search.

It suffices to recognize the following three integer equations, with their
stated widths:

$$
\begin{aligned}
2u+b\operatorname{rev}_{b,a-1}(v)&=D+C-2,                         \tag{4}\\
t&=v+\operatorname{rev}_{b,a}(u),                                \tag{5}\\
(b+1)u-\operatorname{rev}_{b,a}(t)&=D+C-b.                        \tag{6}
\end{aligned}
$$

Once these hold and $U$ begins with one, define $p$ by (2). It is canonical,
and reversing its complemented digits gives the fourth equation of (1).
Equations (4) and (6) then recover the other outer equations exactly.

## 2. Reading mirrored words in the same direction

Write the digits of $U$ **most significant first** as
$A_0,A_1,\ldots,A_{a-1}$, with $A_0=1$. Read $V$ and $Q$ from their
least significant ends:

$$
B_j=\text{digit }j\text{ of }V,\qquad
Q_j=\text{digit }j\text{ of }Q.
$$

Set $B_{a-1}=0$ because $V$ has width $a-1$. Reading $U$ forward and
$V,Q$ backward aligns all three reversed-word relationships locally.

### 2.1. Carries for equation (4)

Let $e_i$ be the ordinary least-first carries in (4). They satisfy
$e_0=0$, $e_a=1$, and $e_i\in\{0,1,2\}$. The last bound follows because
at most two copies of one digit, one additional digit, and a carry of at
most two are added in a column. Reverse their indexing:

$$
E_j=e_{a-j},\qquad E_0=1,\quad E_a=0.
$$

The digits of $D+C-2$ below its highest digit are zero at the most
significant column, $b-1$ in the middle columns, and $b-2$ at the last
column. Thus

$$
2A_j+B_j+E_{j+1}=R_j+bE_j,                                     \tag{7}
$$

where

$$
R_j=\begin{cases}
0&j=0,\\
b-1&1\le j\le a-2,\\
b-2&j=a-1.
\end{cases}
$$

For $a=2$, there are no middle columns.

### 2.2. Carries for equation (5)

Let $d_j\in\{0,1\}$ be the ordinary carries in the addition defining
$t$. Its input width and output width are both $a$, so $d_0=d_a=0$.
With the aligned directions above, its columns are simply

$$
B_j+A_j+d_j=Q_j+bd_{j+1}.                                      \tag{8}
$$

### 2.3. Signed carries for equation (6)

Let $u_i$ be the least-first digits of $u$, with $u_{-1}=u_a=0$.
Equation (6) has column relation

$$
u_i+u_{i-1}-Q_{a-1-i}+f_i=K_i+bf_{i+1}.                       \tag{9}
$$

Here $K_i$ are the digits of $D+C-b$. The boundary conditions are
$f_0=f_a=0$: at the highest position, $A_0=1$ already accounts for its
leading one. All intermediate $f_i$ lie in $\{-1,0,1\}$.
To verify that bound directly, assume it at the previous column. The raw
quantity $u_i+u_{i-1}-Q_{a-1-i}+f_i-K_i$ is greater than $-2b$ and
less than $2b$; if it is a multiple of $b$, its quotient is therefore
$-1$, zero, or one. The base case is $f_0=0$.

Reverse the carry indexing:

$$
F_j=f_{a-j},\qquad F_0=F_a=0.
$$

The most-significant inner digit of $D+C-b$ is zero, its middle digits
are $b-1$, and its final digit is zero. Taking $A_a=0$, equation (9)
becomes

$$
A_j+A_{j+1}-Q_j+F_{j+1}=S_j+bF_j,                              \tag{10}
$$

where $S_0=S_{a-1}=0$ and $S_j=b-1$ in the middle.

## 3. The finite transducer

A state is the four-tuple

$$
(A,E,d,F)\in\{0,\ldots,b-1\}\times\{0,1,2\}
                  \times\{0,1\}\times\{-1,0,1\}.
$$

There are at most $18b$ states. Start with $(1,1,0,0)$ and apply exactly
one special first-column transition. Subsequently use any number of
ordinary middle-column transitions before terminating at an accepting
state.

For the special transition set $R=S=0$; for every middle transition set
$R=S=b-1$. From $(A,E,d,F)$:

1. Choose $E'\in\{0,1,2\}$ and define
   $B=R+bE-2A-E'$. Reject unless $0\le B<b$.
2. Compute $(d',Q)$ by division with remainder:
   $B+A+d=bd'+Q$, $0\le Q<b$.
3. Choose $F'\in\{-1,0,1\}$ and define
   $A'=S+bF-A+Q-F'$. Reject unless $0\le A'<b$.
4. Move to $(A',E',d',F')$. The transition emits the derived $B,Q$
   digits and advances to the next $U$ digit $A'$.

Every state has at most nine outgoing transitions. The graph can be
exhausted by ordinary breadth-first traversal, without a length cutoff.

### 3.1. Exact accepting states

At the final column, set $B=0$, $E'=0$, $A'=0$, $F'=0$, and $d'=0$.
Equation (8) gives $Q=A+d$. Equation (10) becomes
$0=bF+d$, which, within the carry ranges, requires $F=d=0$.
Equation (7) then becomes

$$
2A=b-2+bE.                                                       \tag{11}
$$

Consequently the accepting states are precisely

$$
(b-1,1,0,0)
$$

in every base, and also

$$
(b/2-1,0,0,0)
$$

when the base is even. A state must of course be reachable from the
special first transition before it contributes an accepted word.

### 3.2. Necessity, sufficiency, and the all-width conclusion

Every outer solution gives digits and carries satisfying (7), (8), and
(10), hence an accepted path. Conversely, any accepted path gives legal
$U,V,Q$ digits and all required carry boundaries. Summing their column
identities with place values reconstructs (4), (5), and (6) exactly.
Equation (2) supplies a valid $P$, recovering every equation in (1).
Thus accepted paths and outer solutions agree, with $U$ uniquely
determining $V,P,Q$.

One special transition followed by $a-2$ middle transitions represents a
word of width $a$. Graph reachability therefore quantifies over every
$a\ge2$, not just a sample of lengths. If no accepting state is reachable,
no width can work. If one is reachable, a shortest path gives the minimal
width for this architecture. The surviving graph after removing states
that cannot reach acceptance describes the entire accepted word language.

Width one cannot contribute an omitted exception: then $V$ is empty,
$p=u+1$, and $t=u$, forcing $2(u+1)=b(u+1)$. Only $b=2$ is possible,
and its canonical one-digit $u=1$ produces $p=2$, which does not fit.

### 3.3. No odd base can admit this outer architecture

The automaton gives a universal obstruction stronger than a finite list
of unsuccessful odd bases. Let

$$
T=(b-1,1,0,0)
$$

be the accepting state present in every base. Consider any middle-column
transition from $(A,E,d,F)$ to $T$. Its target has $A'=b-1$, $E'=1$,
$d'=0$, and $F'=0$. The transition equations reduce to

$$
B=b-2+bE-2A,\qquad Q=B+A+d,\qquad
b-1=b-1+bF-A+Q.
$$

The last equation says $Q=A-bF$. Because both $A$ and $Q$ are legal
digits, $F=1$ would make $Q<0$, while $F=-1$ would make $Q\ge b$.
Therefore $F=0$ and $Q=A$. The addition equation then gives $B+d=0$;
both terms are nonnegative, so $B=d=0$. Substituting into the first
equation gives

$$
2A=b-2+bE.
$$

Thus **every predecessor of $T$ is itself an accepting state**. When
$b$ is odd, the only solution in the state ranges is $A=b-1,E=1$:
$E=0$ gives a nonintegral $A$, and $E=2$ gives $A>b-1$.
Consequently the only possible predecessor of $T$ in an odd base is $T$
itself.

The special initial transition cannot enter $T$ either. Its initial
state is $(1,1,0,0)$, and specifying $E'=1,F'=0$ gives

$$
B=b-3,\qquad Q=b-2,\qquad A'=b-3,
$$

which disagrees with the required $A'=b-1$. For odd bases $b\ge3$
these are the only possible derived digits; base two is outside this
odd-base argument.

Any finite path reaching $T$ would have a first visit to $T$. That visit
can be neither an initial transition nor a middle transition from a
different state, a contradiction. Since $T$ is the sole accepting state
in an odd base, **no odd base admits an outer shell satisfying (1), at
any width**. This excludes this architecture in bases 11 and 17 even
though other known constructions prove Lychrel numbers in those bases.

Combining this result with $3u\equiv1\pmod{b-1}$ from the preceding
note yields the universal necessary base condition

$$
\boxed{b\equiv0\ \text{or}\ 2\pmod6.}
$$

It is not sufficient: the complete graphs for bases such as 6, 8, and 12
still have no accepted path. In an even base, the predecessor argument
also permits the other accepting state $(b/2-1,0,0,0)$. It therefore does
not by itself prove that the complete language in every even base has a
single shortest prefix followed by padding; that stronger language
statement in Section 4 is justified only by the listed complete graphs.

## 4. Complete classification in bases 2 through 36

The graph generator is
[`scripts/outer_carry_automaton.py`](../scripts/outer_carry_automaton.py).
The full reachable graphs, all transitions, accepting states, shortest
words, and language witnesses are saved in
[`results/outer_carry_automata_bases2_36.json`](../results/outer_carry_automata_bases2_36.json).
Reproduce them with

```bash
python3 scripts/outer_carry_automaton.py \
  --min-base 2 --max-base 36 \
  --output results/outer_carry_automata_bases2_36.json
```

This calculation restricts the **base range**, but imposes **no width
bound**. The bases admitting an outer shell are exactly:

| Base | Minimum prefix width | Shortest $U$ |
| --- | --- | --- |
| 2 | 2 | `10` |
| 14 | 7 | `1B54536` |
| 20 | 4 | `1H59` |
| 24 | 7 | `1L5CL6B` |
| 26 | 8 | `1N5ELA6C` |
| 36 | 29 | `1X5OLSG4PJW8IX6MPKUCCBD9H1V9H` |

For each of these six bases, the trimmed graph is a single directed path
followed by a self-loop emitting the maximum digit. Its last two states
accept, and earlier states do not. The saved graph explicitly verifies
these properties. Consequently its complete prefix language is

$$
\boxed{U=U_{\min}(b-1)^j,\qquad j\ge0.}
$$

The other outer words are precisely the corresponding padding
$(0^jV_{\min},P_{\min}0^j,(b-1)^jQ_{\min})$.
This proves that longer widths in these bases provide no new outer
mechanism within this architecture. It upgrades the earlier bounded
observation through width 16 for base 26 to an all-width classification.
The other bases from 2 through 36 have no reachable accepting state and
therefore admit no outer shell of this type at any width.

### 4.1. The entire surviving base-26 graph

The full reachable graph has 225 states. Exactly eight can reach an
accepting state. Starting after the special transition, their unique path
is

$$
\begin{aligned}
(23,1,0,0)&\to(5,0,1,-1)\to(14,1,0,0)\\
&\to(21,1,1,0)\to(10,0,1,-1)\to(6,0,0,-1)\\
&\to(12,0,0,0)\to(25,1,0,0)\to(25,1,0,0)\to\cdots.
\end{aligned}
$$

The last two distinct states accept. Prepending the forced leading one,
the digit labels before the self-loop are `1N5ELA6C`. The loop appends
`P`. Hence the complete base-26 language is `1N5ELA6C` followed by any
number of `P` digits. This is a finite graph certificate for the
classification; the derivation above is what makes that certificate cover
arbitrarily long words.

### 4.2. The width-29 shell in base 36

The shortest accepted outer words in base 36 are

```text
U = 1X5OLSG4PJW8IX6MPKUCCBD9H1V9H
V = H9W1H9DBBBUKQM5YI7WKQ3FSMO5X
P = Z2UBE7JVAG3RH2TDAF5NNOMQIY4QI
Q = HR4XIQMONO6FACT3GR4G9UK8EAU2Y
```

Substitution verifies all four original outer equations. The endpoints
are unequal for both shell types: $U$ starts with `1`, $V$ ends with `X`;
$P$ starts with `Z`, $Q$ ends with `Y`. Thus a compatible closed core,
if found, would have automatic nonpalindrome witnesses from these fixed
blocks. This note does not supply such a core or claim a base-36 Lychrel
family from this shell alone.

## 5. Verification and interpretation

The automaton's counts at every width 2 through 12 were compared against
the independently derived binary-carry enumerator for every base 2
through 36: all 385 comparisons agree. This detects indexing and terminal
condition mistakes but is not the all-width argument.

The shortest accepted word and padding at additional lengths were also
checked directly against the original outer equations. The universal
width result follows from the necessary-and-sufficient finite transducer,
exhaustion of all reachable states, and the complete trimmed-graph witness.
The code retains every reachable state and edge in the result, including
rejected branches, so an independent checker can inspect the negative
classifications rather than trusting a status label.

The independent validation record is
[`results/outer_carry_automaton_validation.json`](../results/outer_carry_automaton_validation.json).
It includes 3,418 comparisons between the optimized transition generator
and direct solution of the three column equations over every possible
target state, the 385 bounded-count comparisons, and 30 direct outer-equation
checks using zero, one, two, ten, and 37 padding digits in all six successful
bases. These regression checks complement the finite-state proof.

This construction gives an all-base **algorithm**, not a closed formula
for which of all integer bases work. The modular obstruction
$3u\equiv1\pmod{b-1}$ remains a useful immediate rejection when
$b\equiv1\pmod3$. The automaton is stronger for a specified base: for
example, it also excludes this architecture in bases 3, 5, 6, 8, 11, 17,
and many others that are not rejected by that congruence.

The new remaining questions are a closed arithmetic description of the
successful bases, and compatible recurrent core languages for the allowed
outer shells. In base 26 the outer language is now completely classified;
searching longer outer blocks of this same form cannot produce a different
shell.

A second [independent graph checker](../scripts/validate_outer_carry_language_independent.py)
reconstructs transitions without importing the automaton generator, rebuilds
all 35 reachable graphs, checks the trimmed-language witnesses, and replays
the original equations with up to 1,000 padding digits. Its separate
[validation record](../results/outer_carry_language_independent_validation.json)
is reproducible with `python3 scripts/validate_outer_carry_language_independent.py`.

## 6. Base-36 short-core search and complete follow-up of its survivors

The newly identified base-36 outer words were paired with every fixed-width
core of widths one, two, and three, including leading zeros. This tests
$36+36^2+36^3=47,988$ cores. It does not test every base-36 integer or every
possible core width.

The normalized map removes matched leading `Z` and trailing `0` digits
using the exact identity

$$
A_k(ZW0)=A_{k+1}(W).
$$

A repeated remaining core with positive accumulated shell growth would
therefore give an infinite growing orbit. Each core-map step represents
two reverse-and-add steps. Both width-domain checks from the core-map
derivation remain mandatory at every step.

The initial exhaustive commands were

```bash
python3 scripts/search_shell_core_map.py \
  --bases 36 --widths 1 2 3 --mode normalize --max-core-steps 64 \
  --output results/shell_core_base36_cycles.json
python3 scripts/search_shell_core_map.py \
  --bases 36 --widths 1 2 3 --mode four-step \
  --output results/shell_core_base36_returns.json
```

No core satisfied the immediate four-step return identity, and no growing
or nongrowing normalized recurrence was found through 64 core steps.
The normalized search classified the initial cores as follows:

| Initial width | Tested | Central value outside its width | Image outside its width | Reached 64-step bound |
| --- | ---: | ---: | ---: | ---: |
| 1 | 36 | 1 | 35 | 0 |
| 2 | 1,296 | 18 | 1,277 | 1 |
| 3 | 46,656 | 666 | 45,973 | 17 |
| Total | 47,988 | 685 | 47,285 | 18 |

The four-step search has its own full counts in
[`shell_core_base36_returns.json`](../results/shell_core_base36_returns.json):
685 cores fail the central-width condition, 34,730 fail an image-width
condition, and 12,573 fit both intermediate widths but fail the return
identity. The recurrence count is zero.

### 6.1. The eighteen survivors reduce to two common branches

The only width-two survivor is `11`. It maps to the width-three core
`061`, with central word `030`. The width-three survivors are

```text
Sum-six group: 061 151 241 331 421 511 601
Sum-nine group: 091 181 271 361 451 541 631 721 811 901
```

This grouping has an exact algebraic explanation. For a width-three core
$W=[a,c,1]$ in base $b=36$,

$$
w=ab^2+cb+1,\qquad r=b^2+cb+a.
$$

Substituting into the core-map central value gives

$$
\begin{aligned}
z&=w-b^3+br+b-1\\
 &=b((b+1)(a+c)+1).
\end{aligned}
$$

Thus the central word depends only on $a+c$. All cores with the same sum
have an identical full first successor $H_k$, and hence coalesce before
the next core state. The sum-six group has central word `0670` and common
next core `0DD1`; the sum-nine group has central word `09A0` and common
next core `0JJ1`. These leading zeros remain part of the respective
width-four cores.

### 6.2. All survivors leave the domain before the next bound

A dedicated follow-up retained complete finite traces and independently
checked their full integer arithmetic:

```bash
python3 scripts/base36_core_followup.py \
  --initial-core-steps 64 --followup-core-steps 256 \
  --output results/shell_core_base36_survivors.json
```

The output is
[`shell_core_base36_survivors.json`](../results/shell_core_base36_survivors.json).
The follow-up finds:

| Starting cores | Number of cores | Completed core steps before exit | Core width at exit | Exit reason |
| --- | ---: | ---: | ---: | --- |
| `11` | 1 | 69 | 71 | Image exceeds its designated width |
| Sum-six width-three group | 7 | 68 | 71 | Image exceeds its designated width |
| Sum-nine width-three group | 10 | 86 | 89 | Image exceeds its designated width |

The failure occurs on the next attempted core transition after the number
of completed steps in the table. None of these traces absorbs a maximum/zero
boundary pair; their shell shift remains zero. All eighteen survivors are
therefore resolved as domain exits, with none remaining at the 256-step
bound.

The script checks all 1,405 successful recorded core transitions using
ordinary integer digit reversal of the full base-36 words, constructed
independently from the core-map polynomial. Each check confirms both
reverse-and-add steps and that the even and odd intermediate words are
nonpalindromic. These are finite regression checks, not infinite-step
certificates. No genuine closed family was found to submit to
`verify_affine_family`.

Combining the exhaustive initial enumeration with the survivor follow-up,
all 47,988 tested cores leave this normalized core-map domain before any
recurrence is obtained. This is a complete negative result for these
initial core widths within the specified map. It does **not** prove that
the full numerical trajectories reach palindromes, cannot later re-enter
an appropriate shell, or lack a different certifiable structure.
