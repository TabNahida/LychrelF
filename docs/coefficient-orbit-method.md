# Exact coefficient-orbit exploration and certificates

**English** · [简体中文](coefficient-orbit-method.zh-CN.md) · [Topic index](topics.md)

[`lychrelf/coefficient_orbits.py`](../lychrelf/coefficient_orbits.py) explores
reverse-and-add directly on a quadratic family

```math
P(q)=Aq^2+Bq+C,\qquad q=b^k.
```

It derives each reversal by the three-block identity in
[Two-front dynamics](two-front-dynamics.md), without fitting or interpolating
sample values. A successful result proves an infinite parameterized family
above an explicit parameter bound. It does not verify a separately supplied
integer seed or claim a new construction.

## 1. Public API and supported inputs

```python
from lychrelf.coefficient_orbits import (
    reverse_coefficients,
    explore_coefficient_orbit,
)

one_step = reverse_coefficients(10, (1, 0, 12345))
family = explore_coefficient_orbit(4, (320, -20, 0), max_steps=12, min_k=2)
assert family["status"] == "verified_coefficient_family"
assert family["period"] == 6
```

Coefficients are supplied in descending degree order `(A, B, C)`, as
integers, `Fraction` values, or exact rational strings. Floating-point
values and booleans are rejected. A must be positive, C must be integral,
and the denominators of A and B must divide powers of the base. For example,
a denominator eight is supported in base six because it divides $6^3$.
The denominator need not itself be an integral power of the base.

This covers the integer coefficients of the distinct-extreme-run families
and their exact reversals. It does not cover all rational polynomials that
happen to be integer-valued at powers of the base; denominators coprime to
the base can require a different construction. Unsupported input is
rejected, not classified as an impossible family.

`max_steps` bounds the number of derived transitions. `min_k` is a lower
bound on the **original** input parameter; the proof can impose a larger
one. The report is JSON-serializable and retains exact rational values as
strings.

## 2. One reversal and its precise domain

For integral coefficients, define

```math
e=[C<0],\quad D=B-e,\quad f=[D<0],\quad H=A-f.
```

If $H\ge1$ and $`q>\max(|C|,|D|)`$, then

```math
P(q)=Hq^2+(D+fq)q+(C+eq)
```

is a valid decomposition into a canonical high block and two k-digit
low blocks. Let $h=\mathrm{len}_b(H)$, and define

```math
\sigma_b(x)=
\begin{cases}
R_b(x)/b^{\mathrm{len}_b(x)},&x\ge0,\\
1-R_b(-x-1)/b^{\mathrm{len}_b(-x-1)},&x<0,
\end{cases}
```

with the nonnegative branch equal to zero at zero. Fixed-width reversal
of each low block gives

```math
R_b(P(q))=b^h\sigma_b(C)q^2+
b^h(\sigma_b(D)-e)q+R_b(H)-b^hf. \qquad\text{(1)}
```

The module stores the two borrow bits, D, H, h, the input and reversal
coefficients, and the least nonnegative integer K satisfying
$`b^K>\max(|C|,|D|)`$. These records explain each reversal on an entire
domain; they are not finite observations.

The valid reversal can have fractional coefficients. For example,

```math
R_{10}(q^2+12345)=\frac{54321}{10000}q^2+1,
\qquad q=10^k,\quad k\ge5.
```

The original numeral has $2k+1$ digits. Its reversal starts with
`54321`, so the factor is $10^{2k-4}$; this explains the denominator
$10^4$. Ignoring the high block's width would introduce an extra
factor of ten.

## 3. A single parameter origin for the entire path

Suppose a coefficient denominator requires replacing the current q by
$b^tQ$. Every saved phase and every saved reversal is transformed by

```math
(A,B,C)\longmapsto(b^{2t}A,b^tB,C). \qquad\text{(2)}
```

Applying (2) only to the current phase would invalidate all earlier
transitions and could create a false return. The implementation rescales
the complete saved path whenever an origin changes.

The shift t is chosen so that both new nonconstant coefficients are
integral. If their normalized high block would still be zero, one further
shift makes the leading coefficient large enough to ensure $H\ge1$.
All arithmetic uses integers and `Fraction`; no coefficient is rounded.

Let S be the sum of the shifts. The final report uses

```math
q_{\mathrm{original}}=b^S Q,\qquad Q=b^k.
```

Each phase keeps its original derivation unchanged, including its origin
$S_j$, together with its coefficients in the final common Q. If its
derivation originally required $`k_j\ge K_j`$, its final requirement is

```math
k\ge\max(0,K_j-(S-S_j)). \qquad\text{(3)}
```

Indeed, the original derivation parameter equals $k+(S-S_j)$.
This is an exact translation of an integer lower bound, not an empirical
relaxation. The caller's original `min_k` similarly becomes
$`k\ge\max(0,\text{min\_k}-S)`$.

The final common bound K is the maximum of these translated reversal
bounds, the caller's bound, and every nonpalindromicity bound below.
The report's `minimum_original_parameter` is exactly $S+K$.

## 4. Excluding all future palindrome parameters

For each processed phase, form the exact difference

```math
\Delta(Q)=P(Q)-R_b(P(Q)).
```

An identically zero difference makes that phase palindromic throughout
its reversal domain. Exploration stops with
`identically_palindromic_phase`; it does not issue a family certificate.

Otherwise, remove zero leading coefficients. If the resulting polynomial
has positive degree d and leading coefficient $a_d$, use the exact
Cauchy bound

```math
M=1+\max_{i<d}|a_i/a_d|.
```

All complex roots have absolute value at most M. The module chooses the
least nonnegative K with $`b^K>M`$, using integer/rational comparisons.
The strict inequality matters: equality with a root bound does not exclude
a root. A nonzero constant difference has no roots and adds no parameter
restriction.

Root bounds are recomputed from the final, commonly scaled coefficients.
Consequently each phase's stored exclusion refers to the same Q as its
stored transition. The bounds are safe rather than optimal; a smaller
seed can require a sharper word argument or a separate entry proof.

## 5. Scaled closure, including an initial path

The explorer compares every successor with earlier coefficient triples in
the same parameter origin. A return to phase s is accepted only when a
positive integer g satisfies all three exact equations

```math
A_{\mathrm{return}}=b^{2g}A_s,\qquad
B_{\mathrm{return}}=b^gB_s,\qquad
C_{\mathrm{return}}=C_s. \qquad\text{(4)}
```

Equality of constant terms, a partial boundary recurrence, or scaling just
the leading coefficient is insufficient. A base-power ratio in the leading
coefficient must have an even positive exponent. Zero growth is rejected;
it cannot describe a positive numerical reverse-and-add cycle.

Suppose the return occurs after p transitions from phase s. At every
$k\ge K$, the processed initial path reaches phase s without a
palindrome. Equation (4) identifies the cycle's successor with phase s at
parameter $k+g$. Since $g\ge1$, the same domain and all exclusions
hold on the next cycle. Induction proves that every initial family member
with original parameter at least $S+K$ avoids palindromes forever.

This includes finite paths before the recurrent phase. It remains a proof
about the given parameterized family. The fields `specific_seed_verified`
and `seed_prefix_verified` are both false: no separately supplied integer
seed is asserted to enter it.

When the transition limit is reached first, the status is
`no_return_within_limit`. Its exact finite transitions remain useful
research evidence but do not establish infinite avoidance. Increasing
parameter origins along a nonclosing path is never reported as an infinite
proof.

## 6. Recovered controls and a rescaling regression case

The independent tests recover the power-of-two family directly from

```math
(A,B,C)=((b+1)b^3,-(b+1)b,0),
```

with the expected period $2\log_2 b+2$. Bases 2 through 64, restricted
to powers of two, are included. The general coefficient bounds give
original $k\ge5$ for these runs; the sharper existing word proof
already establishes $k\ge2$.

Using only the initial polynomial of each saved nonpower control, the
explorer recovers the full cycle and every intermediate reversal:

| Base | Recovered period | Parameter growth | Common original parameter lower bound |
| --- | ---: | ---: | ---: |
| 11 | 6 | 1 | 51 |
| 17 | 6 | 1 | 52 |
| 26 | 4 | 1 | 15 |

These conservative lower bounds belong to this generic three-block
derivation. The existing digit-word certificates already cover the source
families starting at their original parameter zero.

The input $q^2-5q+1$ in base two exercises a less trivial path:

```python
report = explore_coefficient_orbit(2, (1, -5, 1), max_steps=12)
assert report["parameter_origin_shift"] == 3
assert report["cycle"] == {
    "start_step": 7,
    "return_step": 11,
    "period": 4,
    "parameter_growth": 1,
}
assert report["minimum_original_parameter"] == 10
```

The first change of origin is one step; a later fractional reversal forces
another change of two. Both apply to all earlier phases. In the final
parameter Q, the recurrent phase is
$768Q^2-24Q$, and the closing successor is
$3072Q^2-48Q$, exactly its substitution $Q\mapsto2Q$.
This is a regression case for reaching the known binary family through a
parameterized prefix, not a novelty claim or a minimal parameter bound.

## 7. Validation and remaining scope

Run the focused tests with

```bash
python3 -m unittest discover -s tests -p 'test_coefficient_orbits.py' -v
```

The tests check independent digit arithmetic on the reported domains,
the correct fractional reversal width, denominators in a composite base,
repair of a zero high block, all controls above, common rescaling across
an initial path, exact three-coefficient returns, strict root exclusions,
and rejection of finite prefixes or palindromic phases as certificates.

The method uses exact rational arithmetic and a documented induction, not
a separate formal theorem-prover kernel. It currently requires quadratic
input with base-power denominators in A and B and an integral C. A search
that finds no return within its bound gives no general nonexistence result.

All intermediate coefficient triples, reversal derivations, changes of
origin, root bounds, and closure identities for the ten controls are saved
in [coefficient_controls.json](../results/coefficient_controls.json).
Regenerate that record with `python3 scripts/recover_coefficient_controls.py`.

The separate [independent audit](coefficient-orbit-audit.md) checks translated
boundaries, prefix rescaling, second cycles, and universal nonpalindromicity
using a strict triangle-inequality argument in addition to the root bound.
