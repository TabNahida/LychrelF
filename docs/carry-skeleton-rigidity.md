# Necessary equations for transferring a fixed carry layout

**English** · [简体中文](carry-skeleton-rigidity.zh-CN.md) · [Topic index](topics.md)

Can a known family in base 11, 17, or 26 be transferred to another base
simply by changing its digits? The answer depends on which parts of its
structure are kept. This note gives an exact obstruction when the phase
layout, run-length growth, and column carries are preserved.

For each of the five published controls in the repository, these conditions
force its original base. They even force its original digit assignment over
the rationals. This is a statement about the specified structure, not about
all Lychrel numbers or all constructions of the same period.

## 1. What remains fixed and what becomes unknown

Start with a certified affine family `F_j(m)`, whose phase `j` has runs of
length `a + g*m`. Keep the ordered layout and the update `m -> m+1` at
the cycle boundary. The number of phases remains fixed.

Each constant digit position becomes an independent unknown. Thus two
equal adjacent fixed digits in the reference word are allowed to become
different. All positions in one growing run share a single unknown, because
the proposed transferred structure still repeats that digit. Unknowns
belonging to different runs or phases remain independent, even when their
reference digits happen to be equal.

The base is another unknown, denoted `beta`. Digit bounds and nonzero leading
digits are deliberately omitted from the linear system. This enlarges its
solution set, making an impossibility result stronger within the stated
layout. A feasible linear solution alone would not prove a valid family.

For the chosen parameter values, preserve each reference column's incoming
and outgoing carries `c_i,c_(i+1)`, including whether the result gains a
leading digit. Carries are the integers zero and one from ordinary
reverse-and-add, not additional unknowns in this calculation.

## 2. Derive one equation per addition column

For a source of width `L`, let `x_i` denote the unknown digit at position
`i` counted from the least significant end. Let `y_i` be the corresponding
successor digit. For every ordinary column,

```math
x_i+x_{L-1-i}+c_i=y_i+\beta c_{i+1}.
```

Equivalently, its residual is

```math
E_i=x_i+x_{L-1-i}-y_i-c_{i+1}\beta+c_i=0. \qquad\text{(1)}
```

If the reference step overflows, the new leading successor digit satisfies
`y_L = 1`, producing one more equation. On the last phase, the successor
layout is phase zero at parameter `m+1`, so growing-run variables appear
at the correct additional positions. Ignoring that boundary would analyze
a different problem.

The coefficients of these equations are small integers. Exact Gaussian
elimination over the rationals can leave a row

```math
\beta-b_0=0. \qquad\text{(2)}
```

To make the conclusion inspectable independently of the elimination code,
the tool retains rational weights `lambda_i` satisfying

```math
\sum_i\lambda_i E_i=\beta-b_0. \qquad\text{(3)}
```

Replaying this combination cancels **all** unknown digits. Any assignment
satisfying the preserved addition columns must therefore use base `b_0`.
Neither numerical sampling nor extrapolation of successful instances is
used in this implication.

## 3. Why a finite set of columns can give a universal obstruction

An all-parameter transfer must satisfy the columns at parameter zero.
Consequently, a necessary equation from those columns alone can rule it
out. We do not infer feasibility at untested parameters from feasibility
at zero. This distinction is the reason one cycle suffices for the
obstructions below.

The result is explicitly anchored at the saved parameter origin. Changing
the initial run lengths, changing their growth, inserting extra phases,
or replacing any carry pattern is a different system. Such changes must
not be claimed impossible by this calculation.

## 4. Exact results for the five controls

```bash
python3 scripts/analyze_carry_skeletons.py
```

The input is `results/known_examples.json`. Each original family is
recertified before its columns are used. Fixed runs are split into
independent positions; only growing runs repeat a shared digit variable.
All experiments use parameter zero, including the closing transition to
parameter one.

| Reference base | Period | Digit unknowns | Equations | Rank including base | Nonzero terms in base witness | Forced base |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 30 | 40 | 31 | 6 | 2 |
| 4 | 6 | 144 | 166 | 145 | 13 | 4 |
| 11 | 6 | 346 | 353 | 347 | 20 | 11 |
| 17 | 6 | 477 | 499 | 478 | 22 | 17 |
| 26 | 4 | 86 | 100 | 87 | 25 | 26 |

The base-four row is Seal's published one-growing-run family, not the
shorter seed-318 power-of-two family. The complete equations, variable-to-
position mapping, and replayable base witnesses are saved in
`results/known_carry_skeletons.json`.

In every row, the rank equals the total number of digit and base unknowns.
The known reference values solve the system, so the rational solution is
unique. The base obstruction itself needs only the displayed compact
combination of 6--25 equations, rather than trusting a reported rank.

As a small fully explicit example, the binary report numbers its equations
starting at zero. Its base witness is

```math
E_2-E_3+E_5-E_6-E_{14}+E_{15}=\beta-2.
```

Using the report's digit-variable indices, those six residuals are

```math
\begin{aligned}
E_2&=x_2+x_5-x_{11},\\
E_3&=x_2+x_4-x_{10}-\beta,\\
E_5&=x_2+x_4-x_8-\beta,\\
E_6&=x_2+x_5-x_8-\beta+1,\\
E_{14}&=x_8+x_{10}-x_{16}+1,\\
E_{15}&=x_8+x_{11}-x_{16}.
\end{aligned}
```

Substitution gives exactly `beta-2`, independently of any digit bounds.
The other four witnesses use the identical integer-column argument with
the recorded rational weights.

## 5. What this changes in the search strategy

Continuous or integer adjustments of digit values while preserving these
specific recurrent carries cannot produce a new-base construction. Useful
searches must instead change carries, layout, growth, or the number of
phases. Separate [mutation experiments](known-family-mutations.md) show
that the certified perturbations return to their original family after
a transient. That convergence is established by their own certificates;
it does not follow from the rigidity result alone.

The result does not exclude wider templates in the same base, different
cores with different carries, longer recurrences, or any decimal Lychrel
number. It is not a general rigidity theorem for every affine family.
The method uses exact arithmetic but is not a formal theorem-prover kernel;
no mathematical novelty is claimed.
