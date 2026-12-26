# Searching every internal carry of a fixed phase layout

**English** · [简体中文](variable-carry-search.zh-CN.md) · [Topic index](topics.md)

The [fixed-carry obstruction](carry-skeleton-rigidity.md) does not forbid a
transfer that changes the carries. This experiment removes that restriction:
every internal carry is an independent Boolean unknown. The phase lengths,
parameter origin, growing-run positions, and period remain fixed. Fixed digit
positions may change independently, even when they were equal in the source.

For the base-26 reference layout, a complete search in base three finds no
assignment, while searches in bases two and 26 find universally certified
families. The binary result is exactly a shifted phase of the known binary
family. The remaining tested bases reach a search budget and remain open
for this layout. These are structural results about a specified layout,
not classifications of Lychrel existence in the target bases.

## 1. Separating digits from carries

Write each source and target word least-significant-first. A column is

```math
x_i+x_{L-1-i}-y_i=b c_{i+1}-c_i.
```

The initial carry is zero. The final carry is fixed by the prescribed
output length: it is one if that length is L+1 and zero if it is L.
For an overflow, the new top digit must be one. Every other carry lies
in {0,1}, since two digits and an incoming carry sum to at most 2b-1.

Using parameter zero in each phase, and parameter one in the closing
phase's target, write the entire system as

```math
M x=r_b(c).
```

The matrix M depends only on the layout, and not on the base or carries.
The base-26 layout has 86 digit variables, 100 equations, rank 86, and
94 internal carries. Every constant position has its own variable;
only positions belonging to one growing run share a digit variable.
The rank statement concerns the digit-only matrix; the previous rigidity
report had rank 87 because it also treated the base as a variable.

Changing carry c_i affects precisely two right-hand-side entries: +b in
column i-1 and -1 in column i. This local sign convention is essential.
The new overflow digit equation has constant right-hand side one and no
free carry variable. Initial and final carries are not search variables.

## 2. Elimination gives an exact Boolean feasibility problem

Rational Gaussian elimination retains each row operation. Since M has
full column rank, it gives:

- 14 dependent-row equations that the right-hand side must satisfy;
- a unique affine rational expression for every digit in terms of the
  94 Boolean carries.

A digit expression can be written

```math
x_j=\frac{a_{j0}+\sum_i a_{ji}c_i}{d_j},\qquad d_j>0,
```

with integer coefficients. It must satisfy

```math
0\le a_{j0}+\sum_i a_{ji}c_i\le(b-1)d_j,
\qquad
a_{j0}+\sum_i a_{ji}c_i\equiv0\pmod{d_j}.
```

For a leading digit, replace the lower bound zero by d_j. These constraints,
together with the dependent-row equations, are necessary and sufficient
for the finite column system with legal canonical digits. There are 100
interval constraints; integrality congruences are retained separately.
The implementation explicitly rejects a rank-deficient digit matrix,
rather than silently fixing its free digits or treating it as infeasible.

## 3. Sound pruning and complete branching

For an interval constraint, sum the already fixed terms. Each unassigned
Boolean term a*c contributes between min(0,a) and max(0,a). If the resulting
interval misses the required interval, no completion exists. The same
calculation with one variable fixed to zero or one can force that variable.
A stale interval within a propagation pass is wider than the updated one,
so it can weaken pruning but cannot discard a valid assignment.

For a congruence, the gcd of the modulus and all remaining coefficients
must divide the residual target. Failure is a sound rejection. Passing
that test is only necessary; it never replaces the full congruence check.
When all carries are assigned, the gcd is the modulus itself, so the
original congruence is checked exactly.

The solver branches over both values of an unassigned carry. A branch is
removed only by these necessary conditions. Therefore a completed search
without a leaf proves infeasibility of the stated finite system. A node
budget stops this argument early and is reported separately:

| Status | Meaning |
| --- | --- |
| `finite_columns_feasible` | A legal assignment solves the finite columns. |
| `no_assignment_for_sampled_layout` | All branches were exhausted; the finite system has no assignment. |
| `node_limit_reached` | Some branches remain unexplored; feasibility is unresolved. |

No floating-point optimization or external solver is used. This is an
exact-arithmetic computational argument with a documented algorithm, not
a theorem-prover certificate of the entire unsuccessful search tree.

## 4. A feasible finite system still needs an infinite proof

For every solution, ordinary digit arithmetic independently replays all
four transitions and the recovered carry strings. Adjacent equal runs are
then merged by adding their initial lengths and growth rates. This is an
identity for every parameter; it preserves the proposed affine family.

The resulting canonical phases are passed to `verify_affine_family`.
That separate verifier proves every transition by exact polynomial
identities and excludes palindromes for every nonnegative integer
parameter. Its status is stored independently from finite feasibility.
A successful finite assignment without this second certificate would
remain only a candidate.
The current solver stops at its first finite feasible assignment, including
when that assignment fails universal certification. It does not then exclude
or enumerate the remaining feasible assignments.

The implementation is [carry_search.py](../lychrelf/carry_search.py).
Reproduce the search and all positive certificates with

```bash
python3 scripts/search_layout_carries.py \
  --reference-base 26 --bases 2 3 26 10 14 20 24 4 8 11 17 \
  --max-nodes 20000 --output results/base26_variable_carries.json
```

The search uses at most 20,000 visited nodes **per target base**:

| Target base | Nodes visited | Result |
| --- | ---: | --- |
| 2 | 6,752 | Feasible; universally certified known binary tail |
| 3 | 17,147 | Exhaustive infeasibility for this layout |
| 26 | 19,265 | Feasible; recovers the original reference digits |
| 4, 8, 10, 11, 14, 17, 20, 24 | 20,000 each | Node limit; unresolved |

Because every all-parameter transfer must work at parameter zero,
infeasibility in base three excludes an all-parameter transfer with these
lengths and growth positions. It does not exclude moving the parameter
origin, changing the lengths, changing the period, or another family.

### 4.1. The binary solution and its exact interpretation

The first phase, in most-significant-first notation, is

```math
10\,1^{10+m}\,01\,0^{10+m},\qquad m\ge0.
```

All four reconstructed phases pass the universal verifier. Their exact
comparison with `base2-family1` in the saved catalogue gives rotation two
and parameter shift seven:

```math
C_j(m)=R_{(j+2)\bmod4}\left(m+7+\left\lfloor\frac{j+2}{4}\right\rfloor\right).
```

Thus the entire candidate is an already known orbit tail, 30 iterations
along the catalogue parameterization. It is a genuine cross-base layout
transfer after changing carries, but not a new binary recurrent family.
The full equality witness is saved in
[the alignment record](../results/base26_variable_carry_alignment.json).
Regenerate it with `python3 scripts/classify_carry_results.py`.

## 5. An earlier, smaller experiment: exactly four carry flips

Before unrestricted Boolean search, a local perturbation experiment tested
exactly four flips from the base-26 reference carry string. If L is a row
basis for the left nullspace of M, consistency requires

```math
Lr_b(c)=0.
```

For each possible flip i, its change contributes a fixed vector v_i to
this condition. Four flips must satisfy

```math
v_i+v_j+v_k+v_l=-Lr_b(c_{\mathrm{reference}}).
```

Hash all pair sums. For each pair, look up its complementary pair and
require i<j<k<l. Every four-element flip set is considered exactly once.
This checks all binomial(94,4)=3,049,501 sets per base without materializing
every quadruple.

Across bases two through 36, no base other than 26 even satisfies the
linear compatibility equations. In base 26, exactly nine flip sets are
linearly consistent. Solving their digits rejects all nine because some
digits are nonintegral or outside their legal bounds. Every rejected digit
value is retained in [the result](../results/base26_four_carry_flips.json).

```bash
python3 scripts/probe_four_carry_flips.py \
  --output results/base26_four_carry_flips.json
```

This experiment covers **exactly four** flips. It does not cover every
Hamming distance up to four, arbitrary carry changes, or another layout.
The separately found binary solution shows why such local perturbation
failures should not be mistaken for a complete transfer obstruction.

## 6. Validation and remaining questions

Small randomized Boolean systems, with signed interval coefficients and
integrality congruences, are compared against complete independent bit
enumeration. The tests separately check budget semantics and recovery of
a certified binary reference family. The positive large-layout assignments
also undergo full scalar replay and universal polynomial certification.

An independent [validation script](../scripts/validate_carry_search.py)
adds 2,000 exhaustive Boolean oracle cases and 6,000 budget checks. It
reconstructs all 1,158 column equations across the five reference layouts,
checks the right-hand sides at multiple bases, replays every elimination
combination, and proves that the equation transformation is invertible by
full modular rank. The [saved validation](../results/carry_search_validation.json)
records all checks. Run `python3 scripts/validate_carry_search.py` to reproduce it.

The remaining questions for this layout are the unresolved target bases,
other feasible assignments in the successful bases, and constraints at
additional parameter values. Combining all-parameter coefficient equations
with carry feasibility may prune candidates more effectively. The broader
research still needs changed layouts and core mechanisms; repeated recovery
of known tails does not supply a new recurrent construction.
