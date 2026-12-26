# Core-return checks at three additional outer-shell bases

**English** · [简体中文](selected-outer-family-core-returns.zh-CN.md) · [Topic index](topics.md)

The [outer-shell arithmetic derivation](outer-base-arithmetic.md) proves
that every base

```math
b_m=3\cdot2^{2m-1}-4,\qquad m\ge1,
```

admits the specified outer shell. The present experiment checks the
separate core-return condition at **exactly three indices**, $m=3,4,5$,
giving bases 92, 380, and 1532. The filename
[`core_return_outer_infinite_family.json`](../results/core_return_outer_infinite_family.json)
refers to the infinite family from which these bases were selected; its
core-return conclusion is not a theorem about every member of that family.

All three selected bases have no core of any fixed width satisfying the
specific two-map return below. This is an all-width conclusion at three
fixed bases, not a finite width search and not a classification of other
return periods or of Lychrel numbers.

A subsequent [universal core-base obstruction](core-base-arithmetic.md)
now proves that every base divisible by four fails this exact return.
It therefore covers the entire outer-base sequence for m>=2. The present
note retains the original three-base experiment and its narrower evidence
scope; the stronger conclusion relies on that additional proof.

## 1. The exact equation tested

For a width-$`\ell`$ core value $W$, with leading zeros retained, let
$R_{b,\ell}$ denote reversal at exactly that width. Define

```math
\begin{aligned}
Z&=W-b^\ell+bR_{b,\ell}(W)+(b-1),\\
F_\ell(W)&=Z+1+R_{b,\ell+1}(Z).
\end{aligned}
```

The map is defined only when both $Z$ and $F_\ell(W)$ lie in
$`[0,b^{\ell+1})`$. The experiment requires both consecutive maps to be
defined and tests

```math
F_{\ell+1}(F_\ell(W))=(b-1)b^{\ell+1}+bW,
\qquad \ell\ge1. \qquad\text{(1)}
```

The right side is the fixed-width word $(b-1)W0$. The full derivation of
the corresponding finite folded carry graph is in
[the core-return automaton note](core-return-automaton.md).

Its states record two boundary digits and eight carry bits. A core is
accepted only if an outside-in path from an initial state reaches a valid
odd center or traverses a valid even-center edge. Exploring the complete
reachable graph therefore covers every finite core width. If neither kind
of accepting center occurs anywhere in that graph, (1) has no solution
at any width for that particular base.

## 2. Reproduced results and independent checks

| Family index m | Base | Reachable states | Edges | States that can reach acceptance | Odd accepting states | Even accepting edges |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 92 | 8 | 8 | 0 | 0 | 0 |
| 4 | 380 | 8 | 8 | 0 | 0 | 0 |
| 5 | 1532 | 8 | 8 | 0 | 0 | 0 |

The permanent script regenerates all three graphs and their complete
state and edge records. The regenerated graph rows exactly matched the
previously saved result before reproducibility and scope metadata were
added to the artifact.

It also imports the independent column-equation checker from
`validate_core_return_automaton.py`, which imports no generator functions.
For each selected base, that checker reconstructs the initial-state set
by enumerating all eight carry bits. For each of the 24 reachable states,
it reconstructs all transitions by enumerating the 256 assignments of
the next eight carry bits and solving the digit equations in a different
order from the generator. The script compares the complete edge sets,
checks both center conditions, and rebuilds reachability and the set of
states that can reach acceptance. These independent checks all pass.

No large enumeration of scalar core values is needed for this reproduction.
The all-width inference comes from the proved graph construction and its
complete reachable graph. The additional checker verifies the implementation
of that construction for the three stated bases.

## 3. Reproduction and scope

From the repository root, run

```bash
python3 scripts/probe_outer_family_core_returns.py
```

The output path can be changed without changing the three checked bases:

```bash
python3 scripts/probe_outer_family_core_returns.py --output /tmp/selected-core-returns.json
```

The output explicitly records the checked indices, checked bases, absence
of a width cutoff, and absence of extrapolation. In particular:

* It does not assert that all bases $b_m$ fail (1).
* It does not exclude a different number of core-map applications, another
  target transformation, or a different shell architecture at these bases.
* It does not prove that reverse-and-add terminates at a palindrome for
  every number in any of these bases.

The outer-shell theorem and the three core obstructions answer different
conditions of the construction. Their combination explains why these
three additional outer-shell bases do not immediately give a family via
the particular four-step architecture (1).
