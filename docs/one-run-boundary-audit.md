# Independent review of the one-run boundary argument

**English** · [简体中文](one-run-boundary-audit.zh-CN.md) · [Topic index](topics.md)

This review checks [the one-run derivation](one-run-boundary-dynamics.md)
and [`lychrelf/one_run_boundaries.py`](../lychrelf/one_run_boundaries.py),
with particular attention to canonical normalization, the two extreme
digits, and exclusion of eventual cycles when $b-1$ is a power of two.
No mathematical or implementation defect was found in those arguments.
No reviewed source file was changed by this audit.

## 1. Canonical normalization

Write $n=b-1$ and $N_k=A b^k+C$, with $`A>0`$. The normalization
$`T=nA b^r\in\mathbb Z_{>0}`$, $b\nmid T$ is unique even for a composite
base. The denominator-clearing loop correctly permits partial base
factors: it rejects only when a remaining denominator has no factor in
common with $b$. Thus, for example, denominators eight in base six are
handled correctly.

Writing $T=nH+d$ and replacing $(H,0)$ by $(H-1,n)$ when $`C<0`$
preserves $T$. The resulting $H$ is nonnegative, and the change selects
the appropriate extreme expansion rather than altering the family.
For the chosen $\alpha=d/n$, the eventual integrality condition is exactly
$\alpha+C\in\mathbb Z$, since $b\equiv1\pmod n$.

The least suffix width $t$ with $`0\le\alpha b^t+C<b^t`$ exists in all
three cases $\alpha=0$, $`0<\alpha<1`$, and $\alpha=1$. Its minimality
prevents the suffix from starting with the bulk digit. Likewise
$b\nmid T$ prevents a nonempty prefix from ending with that digit:
$T=nH+d\equiv d-H\pmod b$. These facts establish an actual canonical
decomposition, including empty boundaries and zero padding.

The lower bound $k\ge\max(0,r+t+1)$ guarantees a nonempty bulk run.
If the prefix is empty, positivity forces $`d>0`$, so this domain also
prevents an unintended leading-zero representation. Fixed source widths
in the reversal formula correctly preserve the effects of suffix zeros.

## 2. Scale, domains, and recurrence certificates

With $B=A b^r$, the local successor coefficient is
$Q=B+b^{h-t}(\bar Z+\alpha)$. If its normalization exponent is $\rho$,
then the original-coordinate exponent is $r'=r+\rho$. Thus the boundary
map is autonomous without silently changing the parameter origin.

A repeated boundary with $r'=r-g$, $`g>0`$, gives
$A'=b^g A$ and the same $C$. The maximum of the finitely many phase
domains and excluded palindrome parameters supplies a sufficient common
domain. The terminal repeated phase need not receive an independent
palindrome check: it is the earlier phase at parameter $k+g$, already
inside that domain. The implementation stops immediately on an
identically palindromic phase before issuing any later recurrence claim.

The length increment is zero or one because every actual reverse-add
step preserves or increases the input length by at most one. On a
boundary return its sum is $g$, since the prefix width agrees and $r$
decreases by $g$. The stored overflow count therefore checks the correct
growth coordinate.

## 3. Extreme digits and finite preperiods

For zero bulk, $C\ge0$ and the nonempty prefix has $\bar H\ge1$.
Hence $`C'=C+\bar H>C`$, the sign remains nonnegative, and the next bulk
is again zero. For maximum bulk, $`C<0`$ and
$\bar H\le b^h-1$, including $h=0$; therefore
$`C'=C+\bar H-b^h<C<0`$, and the next bulk remains maximum.

Both changes are nonzero integers. Boundary equality would force
equality of $C=Z-\alpha b^t$, so neither extreme permits a boundary
cycle. Furthermore, the canonical suffix width must grow without bound:
at zero bulk $`C<b^t`$, while at maximum bulk $-C\le b^t$.

For every bulk digit, normalizing the successor preserves the congruence
$d'\equiv2d\pmod n$, because the removed powers of $b$ are one modulo
$n$. If $n=2^a$, every residue reaches zero in at most $a$ doublings.
It then selects one of the two extreme digits according to the sign of
$C$ and remains there with strict constant drift. A finite symbolic
preperiod cannot evade this obstruction. Base two is included because
its two digits are already extreme.

The scope is exactly the claimed one: growing boundary recurrences with
one constant-digit bulk. This is not nonexistence of Lychrel numbers,
nor an exclusion of two-run constructions, longer repeated blocks, or
trajectories whose fixed boundaries grow indefinitely. Finite coefficient
identities alone do not provide an infinite trajectory at any fixed
parameter if their required domains tend to infinity.

## 4. Additional independent checks

The audit script is
[`scripts/validate_one_run_boundaries_independently.py`](../scripts/validate_one_run_boundaries_independently.py),
with results in
[`results/one_run_boundary_independent_validation.json`](../results/one_run_boundary_independent_validation.json).
Run it from the repository root:

```bash
python3 scripts/validate_one_run_boundaries_independently.py
```

It exercises a deterministic coefficient grid with known normalization
exponents, rather than reusing the original test's randomly chosen words:

- 1,825 coefficient pairs in bases 2, 3, 4, 5, 6, 8, 9, 10, 12, 17,
  18, 33, and 36, with both signs of $r$ and several suffix scales.
- 5,475 direct integer digit and reversal comparisons. At a sufficiently
  large parameter, independently identifying the longest constant run
  recovers the reported canonical bulk exactly.
- 11,026 independent residue trajectories, covering every nonextreme
  digit in every base from 2 through 150. Direct first-repeat detection
  checks both the transient length and eventual period.
- 268 coefficient trajectories in bases 2, 3, 5, 9, 17, 33, and 65,
  covering every initial digit with both constant signs. Their 3,738
  transitions include 2,694 checks of absorbing extreme digits, strict
  integer constant drift, and nondecreasing suffix width.

All checks pass. They supplement the proof review above and are not
a substitute for its universal statements or a formal proof kernel.
