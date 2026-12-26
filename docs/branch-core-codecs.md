# Complete finite-state core codecs in bases 50, 98, and 1286

**English** · [简体中文](branch-core-codecs.zh-CN.md) · [Topic index](topics.md)

The complete returning-core languages in bases 50, 98, and 1286 admit
finite-state literal codecs with respectively **24, 60, and 18 recursive
states**. Every valid code constructs a returning core; every returning
core has exactly one valid code. This conclusion holds at every finite
width. The codes must retain state restrictions: none of these three
complete languages admits a width-preserving bijection with unrestricted
finite words over any positively weighted alphabet and one minimum seed.

The negative result rules out the direct free-alphabet generalization of
the earlier [base-146 codec](base146-core-codec.md). It follows from exact
count contradictions, not from failure to discover suitable operations.
It does not rule out restricted alphabets, auxiliary languages, several
seed types, or codecs with a different length statistic. The constructive
result supplies one such restricted, finite-state alternative.

These statements classify the fixed-width four-half-step core-return
architecture already defined in this repository. They do not classify all
Lychrel numbers in the three bases or resolve the decimal problem. No
mathematical novelty claim is made.

## 1. Objects being classified

Words are most significant digit first, with width preserved even when a
leading digit is zero. Put $M=b-1$, and let $R_n$ reverse exactly $n$
digits. For a width-$`n`$ word $C$, define

```math
Z=C+bR_n(C)+b-1-b^n,\qquad
  \Phi(C)=Z+R_{n+1}(Z)+1.
```

Both quantities must fit width $n+1$. The language $\mathcal T_b$
consists of words for which both successive applications are valid and

```math
\Phi^2(C)=MC0.
```

The source artifact `results/core_constructor_obstructions.json.gz`
contains complete reachable carry graphs, whose construction and earlier
independent audit are described in
[Core constructor obstructions](core-constructor-obstructions.md).
This checkpoint rechecks all three complete graphs with the independent
256-carry transition oracle; it does not infer closure from a width search.

| Base | Reachable states | Useful states | Useful edges | Minimum width | Branch states | Macro paths | Terminal productions |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 50 | 1814 | 174 | 200 | 7 | 24 | 50 | 12 |
| 98 | 18732 | 818 | 880 | 14 | 60 | 122 | 52 |
| 1286 | 8532 | 184 | 202 | 7 | 18 | 36 | 20 |

A useful state can reach a center termination. A macro path can overlap
another macro path in a deterministic suffix. Such overlaps explain why
the terminal-production count can exceed the number of accepting graph
states or edges. The languages remain unambiguous.

## 2. The failed unrestricted-code hypothesis

Write $`t_n=|\mathcal T_b\cap\{\text{width }n\}|`$ and
$`T(x)=\sum_n t_nx^n`$. Let $\ell$ be the minimum width. In these three
bases $t_\ell=1$. Suppose a bijection existed between all finite words
over an alphabet $\Sigma$ and $\mathcal T_b$, with

```math
|\mathrm{encode}(a_1\cdots a_k)|
  =\ell+w(a_1)+\cdots+w(a_k),\qquad w(a)>0.
```

Let $m_j$ count symbols of weight $j$. Finiteness of $t_{\ell+j}$ forces
each $m_j$ to be finite, even if the alphabet is infinite. Because every
finite symbol string is allowed,

```math
F(x):=x^{-\ell}T(x)
  =\sum_{k\geq0}\left(\sum_{j\geq1}m_jx^j\right)^k
  =\frac{1}{1-\sum_{j\geq1}m_jx^j}.
```

Consequently **every nonconstant coefficient of $1/F(x)$ must be
nonpositive**. This necessary condition does not depend on how the code
acts on digit strings.

The exact original graph recurrence is

```math
G_s(x)=o_s+e_sx+x^2\sum_{s\to t\ \mathrm{useful}}G_t(x),
\qquad T(x)=x\sum_{s\ \mathrm{initial}}G_s(x),
```

where $o_s$ indicates an odd center and $e_s$ counts even-center edges.
It determines every coefficient without extrapolation. If
$`F(x)=\sum_{n\geq0}f_nx^n`$ with $f_0=1$, its reciprocal satisfies

```math
d_0=1,\qquad d_n=-\sum_{j=1}^n f_jd_{n-j}.
```

The first positive coefficients are:

| Base | Reciprocal through its first positive term | First contradiction width | Actual cores | Forced free words |
| ---: | --- | ---: | ---: | ---: |
| 50 | $1-x-x^{10}+x^{11}$ | 18 | 2 | 3 |
| 98 | $1-x-x^{22}+x^{23}$ | 37 | 2 | 3 |
| 1286 | $1-x-x^{17}-x^{26}+x^{27}$ | 34 | 13 | 14 |

All unlisted coefficients before the displayed positive term are zero;
these are truncated reciprocal series, not full rational denominators.

For base 50, one symbol of weight 1 and one of weight 10 are forced.
At excess width 11, the distinct free words $1^{11}$, $1A$, and $A1$
would already require three cores, while exactly two exist. Base 98 has
the same contradiction with weight 22 and excess width 23.

For base 1286, the coefficients force one symbol of weight 1, one of
weight 17, and one of weight 26. At excess width 27, there are one
all-unit word, eleven placements of the weight-17 symbol among ten unit
symbols, and two orders of the weight-26 symbol with one unit symbol:
$1+11+2=14$. The complete language has only thirteen cores. Adding further
symbols cannot reduce this number. A single exact coefficient therefore
disproves the unrestricted-code hypothesis for all widths; it does not
merely record a finite search failure.

## 3. Deriving a smaller complete grammar

An original edge $s\to t$ carries a low digit $l$ and a high digit $h$.
Its full continuation contributes $hK_tl$ to the inner-word language
$K_s$. An odd-center termination contributes the empty word; an
even-center edge contributes the one-digit word $h$ instead of a full
two-digit continuation. The initial state has already supplied the final
low digit, which is appended after constructing its inner word.

Keep every useful initial state and every useful state whose useful
out-degree differs from one. If a cycle has only deterministic states,
keep one anchor on it as well. Continue from each kept state along each
outgoing edge until the next kept state. At every discarded state the
continuing edge is unique, so this contraction loses no branching choice.
There is no requirement that discarded states have in-degree one.

For a contracted path with edges $`(h_1,l_1),\ldots,(h_k,l_k)`$,

```math
L=h_1\cdots h_k,\qquad R=l_k\cdots l_1,
```

and the continuation production is $`K_s\supseteq LK_tR`$. Also retain
every possible center encountered before the next kept state. After $j$
full edges, an odd center gives

```math
h_1\cdots h_jl_j\cdots l_1,
```

while an even center on the following edge gives

```math
h_1\cdots h_jh_{j+1}l_j\cdots l_1.
```

The right literal is reversed in both expressions because the graph is
read from the exterior toward the center. Omitting intermediate centers
would give an incomplete grammar even if all ordinary graph edges were
covered.

For each kept state, let $\mathcal Z_s$ be its retained terminal words
and $\mathcal P_s$ its contracted paths. The resulting exact equations
are the least-language equations

```math
\boxed{K_s=\bigsqcup_{z\in\mathcal Z_s}\{z\}
  \ \sqcup\!\bigsqcup_{p\in\mathcal P_s}L_pK_{t(p)}R_p.}
```

If initial $i$ emits final digit $a_i$, then

```math
\boxed{\mathcal T_b=\bigsqcup_i K_i a_i.}
```

All literal productions, initial choices, and state mappings are printed
in [Complete literal tables](branch-core-literal-tables.md). The JSON
certificate additionally records every original vertex and edge in every
path and terminal witness. Thus the construction can be reviewed without
recovering its rules from observed counts.

### Completeness and uniqueness at arbitrary width

Take an accepted original path. Its initial vertex is kept. Until the
next kept vertex, all intermediate ordinary transitions are forced. If it
terminates sooner, the corresponding terminal word has been retained;
otherwise its first segment is exactly one macro path. Repeating this
argument decomposes every finite accepted path into macro paths and one
terminal. Conversely, expanding such a code reproduces a valid original
path and a checked center, so it produces a returning core.

Two accepted original paths for one core would assign different carries
to the same fixed-width integer operations. Positional addition has
unique carries, so this is impossible. The same reasoning applies to an
auxiliary state: prepend any fixed path reaching it from an initial state;
two inner derivations would give two complete derivations of one core.
The kept-vertex decomposition of any original path is unique. These facts
prove the displayed unions disjoint and the code bijective. They also
justify checking ambiguity in the decoder.

Deterministic suffix sharing does not undermine this argument: preceding
branch choices are retained, while any specific accepted original path
still has exactly one kept-vertex decomposition. The independent audit
therefore checks set coverage of original edges, not an incorrect claim
that macro paths are edge-disjoint.

## 4. A concrete base-1286 decoding example

Use the zero-based state labels in the literal tables. The full language is

```math
\mathcal T_{1286}=K_1\,0\ \sqcup\ K_7\,322
                               \ \sqcup\ K_9\,643.
```

Some short rules are

```math
K_1=1285K_1\,0\ \sqcup\ 1285K_7\,322
                       \ \sqcup\ 1285K_9\,643,
```
```math
K_7=[322,722]K_2[20,722],\qquad [20,528]\in\mathcal Z_2.
```

Initial choice 1, branch choice 0, and terminal choice 0 therefore give

```math
[322,722]\,[20,528]\,[20,722]\,[322]
 =[322,722,20,528,20,722,322],
```

the unique width-7 core. The width of a general code is

```math
1+\sum_{\text{chosen paths }p}2|L_p|+|z|.
```

The base-1286 graph still has a substantial internal branching component;
the 18-state codec is not claimed minimal. In particular, finding a
small unrestricted free alphabet is not a remaining simplification task:
Section 2 rules it out. A smaller restricted-state presentation is still
possible in principle.

## 5. Constructive API and counting

`BranchCoreCode(initial, steps, terminal)` stores an initial choice, a
tuple of state-dependent outgoing path indices, and a terminal index at
the final state. A code is legal exactly when each choice exists in its
current state. Thus the code language is regular as a language of
initial, path, and terminal tokens. The emitted ordinary digit language
is a nested context language; the regularity assertion does not apply
to that digit language.

```python
from lychrelf.branch_core_codec import BranchCoreCode, BranchCoreCodec

codec = BranchCoreCodec(1286)
code = BranchCoreCode(initial=1, steps=(0,), terminal=0)
word = codec.encode(code)
assert word == (322, 722, 20, 528, 20, 722, 322)
assert codec.decode(word) == code
counts = codec.counts(100)
```

Encoding composes fixed left and right literals without recursive Python
calls. Decoding checks literal contexts by dynamic programming over the
current state and exterior depth; each successful continuation removes a
positive, equal number of digits from both ends. The decoder has no
arbitrary search-depth cutoff and rejects malformed or unaccepted words.

For counting, put

```math
P_s(x)=\sum_{z\in\mathcal Z_s}x^{|z|},\qquad
 A_{st}(x)=\sum_{p:s\to t}x^{2|L_p|}.
```

Then $G=P+AG$ and $G=(I-A)^{-1}P$ as formal power series. Because
$A(0)=0$, every coefficient is determined by strictly smaller widths.
The complete grammar consequently gives an exact rational generating
series at all widths, although no minimized scalar rational function is
claimed here. The implementation computes its coefficients directly.

## 6. Verification, scope, and reproduction

The independent validator imports neither the compressor nor its path
construction algorithm. It rechecks all original graph transitions,
initial states, center tests, reachability, and useful-state closure with
the separate carry oracle. It then verifies every compressed literal
against its original path, all ordinary-edge coverage, deterministic
interiors, initial choices, and every possible intermediate termination.
The complete-graph and path-cover arguments support the all-width theorem.

Separate finite audits provide implementation checks:

| Base | All core words through width 60 | Longer accepted codes checked | Largest longer width |
| ---: | ---: | ---: | ---: |
| 50 | 3673 | 30 | 521 |
| 98 | 717 | 30 | 1545 |
| 1286 | 2408 | 30 | 1326 |

For each of the 6,798 exhaustive words, independently enumerated original
graph words equal directly enumerated encoded words, both codec directions
agree, and the original integer core equations return exactly. The 90
longer codes receive the same integer and round-trip checks. Exact counts
from the original graph and the compressed grammar agree through width
100. The reciprocal certificates are verified by exact convolution and
an independently reconstructed free-word count. Five regression tests
include invalid state-dependent choices, damaged words, the three count
contradictions, and 1,100 nested padding contexts without recursive parsing.

Run from the repository root:

```sh
python3 scripts/certify_branch_core_codecs.py
python3 scripts/validate_branch_core_codecs.py
python3 -m unittest discover -s tests -p test_branch_core_codecs.py -v
```

The generator writes `results/branch_core_codecs.json` and the complete
literal-table document. The validator writes
`results/branch_core_codec_validation.json`, binding both the source graph
and the new certificate by SHA256. Earlier graphs, derivation documents,
and prior codec implementations remain unchanged by these commands.

The next structural question is whether these restricted codecs admit a
smaller presentation with interpretable context operations, and which
branching patterns persist as the base varies. The exact finite-state
descriptions provide a proof-preserving starting point for that question.
