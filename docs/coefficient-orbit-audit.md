# Independent audit of the coefficient-orbit method

**English** · [简体中文](coefficient-orbit-audit.zh-CN.md) · [Topic index](topics.md)

This audit reviews [`lychrelf/coefficient_orbits.py`](../lychrelf/coefficient_orbits.py)
and [its mathematical derivation](coefficient-orbit-method.md), with special
attention to changes of parameter origin, finite symbolic prefixes, translated
domain bounds, exact scaled returns, and exclusion of future palindrome
parameters. **No mathematical issue was found.** This conclusion concerns
the documented supported inputs and proof mechanism; it is not a new
Lychrel construction or a formal proof-kernel claim.

The independently executable audit is
[`scripts/validate_coefficient_orbits_independently.py`](../scripts/validate_coefficient_orbits_independently.py).
Run it from the repository root:

```bash
python3 scripts/validate_coefficient_orbits_independently.py \
  --output results/coefficient_orbit_independent_validation.json
```

The [saved result](../results/coefficient_orbit_independent_validation.json)
retains every tested input, exact report, and per-report audit counts. Random
inputs use the fixed seed 20261019; no nondeterministic sampling is involved.

## 1. Common-origin changes preserve the whole path

For a polynomial $P(q)=Aq^2+Bq+C$, substituting $q=b^sQ$ multiplies the
quadratic and linear coefficients by $b^{2s}$ and $b^s$, respectively, while
leaving the constant coefficient unchanged. The implementation applies
this substitution to every saved phase and reversal, including the
symbolic prefix. Each unchanged local derivation retains the origin at
which it was obtained.

The audit checks both coefficient equality and ordinary integer values.
If the final origin is $S$ and a derivation was obtained at $S_j$, its
stored final coefficients must equal the local coefficients after
substitution by $b^{S-S_j}$. The exact same requirement is checked for its
reversal. Initial values are evaluated both as the original polynomial at
$b^SQ$ and as the first stored polynomial at $Q$.

The denominators supported by the implementation divide powers of the
base. If an $A$ denominator divides $b^e$, a shift with $2s\ge e$ clears
it; a $B$ denominator requires its own exponent bound. A positive integral
leading coefficient can fail the high-block condition only when it equals
one and a middle borrow is needed. One additional origin shift makes the
leading coefficient at least $b^2$, safely exceeding that borrow.
No issue was found in this normalization logic, including composite bases.

## 2. Translated bounds are exact integer-domain statements

Suppose a reversal was derived at origin $S_j$ for powers satisfying
$`b^{k_j}>M_j`$, with least admissible exponent $K_j$. At the final origin,
$`k_j=k+S-S_j`$. Thus the translated lower bound is exactly

```math
k\ge\max(0,K_j-(S-S_j)).
```

For each stored phase, the audit independently verifies the strict inequality
at this translated boundary. If the boundary is positive, the preceding
integer exponent fails the inequality. Ordinary integer reversal is checked
at the boundary and at the next exponent, even when that phase-specific
boundary lies below the final common bound imposed by other phases.

The common bound is independently reconstructed as the maximum of all
translated reversal bounds, all nonpalindrome bounds, and the caller's
original lower bound translated by the final origin. The reported original
bound must equal $S+K$ and must respect the caller's original `min_k`.

## 3. An independent universal root-exclusion check

The orbit module uses Cauchy's root bound. The audit additionally checks a
different sufficient argument for the same claimed positive-parameter domain.
Let

```math
\Delta(Q)=a_dQ^d+\cdots+a_0
```

be the nonzero difference between a phase and its reversal, and let
$Q_0=b^K$ be the reported nonpalindrome boundary. The audit checks the exact
triangle inequality

```math
|a_d|Q_0^d>\sum_{i<d}|a_i|Q_0^i.
```

Dividing by $Q^d$ shows that each term on the right decreases or stays below
its value at $Q_0$ as $Q$ increases. Hence the inequality holds for every
$Q\ge Q_0$, proving that $\Delta(Q)$ cannot vanish anywhere on that
positive domain. This independently checks the universal exclusion, rather
than merely observing nonpalindromes at a few sample parameters.

For a nonzero constant difference, the same comparison reduces to its
absolute value being positive. For an identically zero difference, the
audit confirms that all three coefficients vanish and that no infinite
nonpalindromic-family certificate is issued. It also checks the strictness
and minimal exponent corresponding to each stored Cauchy bound.

## 4. Prefixes and scaled cycle returns

For every successful report, the audit checks all three exact equations
for the returned phase:

```math
A_{\mathrm{return}}=b^{2g}A_s,\qquad
B_{\mathrm{return}}=b^gB_s,\qquad C_{\mathrm{return}}=C_s,
```

with $`g>0`$. It follows the actual integers through every prefix and cycle
edge at the exact common lower bound and at two larger parameters. After
the first return, it independently continues for another complete cycle
using ordinary integer reverse-and-add, comparing the result with phase
$s$ at $b^{2g}Q$.

The binary input $q^2-5q+1$ exercises two common-origin shifts and a
seven-phase symbolic prefix before the four-phase return. A second audit
of the same input imposes original `min_k=17`, checking that a caller's
stronger bound survives the shifts. A future identically palindromic phase
and an intentionally short transition limit exercise the rejection paths.
The failure statuses remain distinct from successful infinite-family
certificates.

## 5. Coverage and results

The deterministic audit covers:

- 60 one-reversal inputs with modest signed coefficients and supported
  fractional nonconstant coefficients, across bases 2, 3, 4, 6, 10, 11,
  12, 17, 26, and 36.
- 40 bounded random coefficient orbits and 15 targeted or stored controls.
- Power-of-two families in bases 2 through 64, restricted to powers of two.
- Exact saved value and reversal coefficients of every phase of the known
  base-11, base-17, and base-26 controls.

All checks pass. The saved totals are:

| Check | Count |
| --- | ---: |
| One-step integer reversal evaluations | 180 |
| Phase-local reversal checks at translated boundaries and their successors | 716 |
| Ordinary integer trajectory edges, including second cycles | 1,326 |
| Independently audited universal positive-root exclusions | 344 |
| Stored reference coefficient identities | 32 |

The 55 orbit reports comprise 12 verified coefficient families, 14
identically palindromic-phase outcomes, and 29 searches with no return
within their chosen limit. These categories are implementation controls and
bounded research outcomes; they do not classify the random inputs outside
their reported scope or establish absence of an eventual return.
