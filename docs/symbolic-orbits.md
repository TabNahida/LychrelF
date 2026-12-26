# Direct exploration of symbolic orbits

**English** · [简体中文](symbolic-orbits.zh-CN.md) · [Topic index](topics.md)

The earlier detector first generates a long trajectory of a single integer,
then fits an affine cycle. `lychrelf.symbolic_orbits.explore_affine_orbit`
instead starts with a whole affine run-length family and constructs its
successors one edge at a time. It needs no preselected cycle length.
Every accepted edge is an exact identity for every allowed parameter.

This makes a structural search inexpensive enough to enumerate short
cores directly. It is still an incomplete search procedure: failing to
certify a template does not prove that its individual members terminate.

## 1. Representation and proposed edges

An input phase has canonical most-first digit runs

```math
F(m)=d_1^{a_1+g_1m}\cdots d_h^{a_h+g_hm},\qquad m\ge0,
```

where neighboring digits differ, the leading digit is nonzero,
$a_i\ge1$, and $g_i\ge0$. Width is retained when reversing.
The optional `phase` field of the input must be zero.

For example, the following file describes the binary family
`10 1^(2+m) 01 0^(3+m)`:

```json
{
  "digits_most_first": [1, 0, 1, 0, 1, 0],
  "initial_lengths": [1, 1, 2, 1, 1, 3],
  "growth_per_cycle": [0, 0, 1, 0, 0, 1]
}
```

Save it as `results/example_initial_phase.json`, then run:

```bash
python3 -m lychrelf symbolic-orbit results/example_initial_phase.json \
  --base 2 --max-steps 64 --output results/example_symbolic_orbit.json
```

At each step, the procedure expands only parameters 0, 1, and 2, computes
their exact successors, and compares their canonical run encodings. The
run symbols must agree; each run length must have the form
`a, a+g, a+2g`, with `g >= 0`. This proposes a successor; it does not
prove one. A deliberately counterfeit perfect fit is rejected in the tests.

Putting $q=b^m$, the exact value of one run is

```math
d\frac{b^a q^g-1}{b-1}.
```

Concatenation gives a polynomial over the rationals. The complete derivation
is in [the symbolic method](symbolic-method.md). An edge is accepted only if

```math
P_{F_i}(q)+P_{R(F_i)}(q)-P_{F_{i+1}}(q)=0
```

coefficient by coefficient. Valid digits and positive run lengths ensure
that the proposed polynomial represents the stated canonical word for
every nonnegative integer parameter. Integer uniqueness then identifies it
with the actual successor. Three samples alone would not establish this.

Each phase also undergoes the full affine nonpalindrome check. If the run
digits are symmetric, all mirrored run lengths must agree at a palindromic
parameter. Solving their linear equations exactly either excludes every
nonnegative integer or identifies a counterexample parameter. A palindrome
at parameter 7 is rejected even though only 0, 1, and 2 are sampled to
propose edges.

## 2. A growing recurrence proves the entire starting family

Suppose the explorer constructs $`F_0,\ldots,F_L`$, proves every edge,
proves every phase nonpalindromic for every $m\ge0$, and finds

```math
F_L(m)=F_a(m+s),\qquad 0\le a<L,\quad s\ge1.
```

The equality is checked directly on canonical runs: symbols and slopes
agree, constant runs are identical, and every growing run's length
increases by its slope times the same positive integer $s$.

For any starting parameter $m_0\ge0$, the first $a$ transitions
reach $`F_a(m_0)`$. Each subsequent block of $L-a$ transitions moves
from $`F_a(m_0+js)`$ to $`F_a(m_0+(j+1)s)`$. All these parameters
remain in the verified domain; all intervening phases are nonpalindromic.
Induction proves that **every integer in the initial template** is Lychrel.
This is the justification for `verified_symbolic_orbit`.

An additional cycle certificate reuses `verify_affine_family`, with slopes
multiplied by $s$. Its cycle variable $z$ represents original
parameters $m=sz$, so that certificate by itself covers the zero
residue class modulo $s$. The universal edges and recurrence above are
what additionally cover all other starting parameters. The report retains
both types of evidence instead of conflating their scopes.

The `proposal` can be passed to `certify_seed` to bind the parameter-zero
integer to the family. A different arbitrary seed still requires its own
checked entry path. The returned `seed_prefix_verified: false` explicitly
means that this separate scalar-seed operation has not yet been performed.

## 3. Failures and parameter boundaries

| Stop reason | What was established |
| --- | --- |
| `phase_can_be_palindrome` | After all preceding verified edges, a stated parameter reaches a palindrome; the universal template claim fails. |
| `successor_run_shape_changes_in_samples` | The proposed successor cannot use one positive-length canonical run shape on the current parameter domain. |
| Negative or nonaffine sampled lengths | The restricted affine successor fit failed. |
| `reverse_add_polynomial_identity_failed` | A finite fit did not satisfy the universal identity. |
| `step_limit_reached` | The recorded finite symbolic prefix is verified, but no growing recurrence was found within the limit. |

The implementation does not split the parameter domain, move its origin,
or search repeated multibit words. For example, a run that disappears at
$m=0$ can make the current encoding fail even when the tail
$m\ge1$ has a uniform encoding. Repeating such domain shifts without
a fixed bound would not prove an infinite trajectory for any fixed seed.

## 4. Direct shell experiments

`scripts/explore_shells.py` enumerates

```math
10(b-1)^k W0^{k+1},\qquad k=k_0+m,\quad m\ge0,
```

using core digits from the set $`\{0,1,b-2,b-1\}`$. It excludes cores
beginning with $b-1$ or ending in zero so that the initial core does not
merge with the variable boundary runs. This is an explicit restriction on
the search space, not a generality assumption about all possible cores.

```bash
python3 scripts/explore_shells.py

python3 scripts/explore_shells.py --bases 2 3 4 5 6 8 10 11 12 \
  --core-lengths 5 6 --minimum-k 5 \
  --output results/symbolic_shell_search_wide.json
```

| Experiment | Bases | Core widths | Minimum k | Templates | Certified | Palindromic parameter | Shape change |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Default | 2 through 16 | 2, 3, 4 | 3 | 2,516 | 15 | 937 | 1,564 |
| Wider cores | 2, 3, 4, 5, 6, 8, 10, 11, 12 | 5, 6 | 5 | 20,616 | 14 | 4,421 | 16,181 |

The step bound is 64 in both runs. Every template stopped before that
bound; no polynomial-identity failure occurred. The records preserve
compact outcomes for every core, full witnesses for every success, and the
longest uncertified symbolic trace in each base. The parameter-zero seed
of every success was independently bound with `certify_seed`.

The 29 successes are templates, not 29 distinct dynamical families.
Exact rotation-and-shift comparisons identify all of them with either
the binary seed-22 or seed-77 families, or the existing power-of-two family
in bases 4, 8, or 16. The search found no new orbit class under that relation.
No non-power-of-two base was certified in this restricted search.

The comparisons recheck all 29 seed certificates and preserve the full
alignment witnesses in `results/symbolic_shell_equivalences.json`:

```bash
python3 scripts/compare_shell_families.py
```

An illustrative result is core `01011` in base two. It closes after four
steps but fails the odd-intermediate criterion in
[the core-map theorem](binary-core-dynamics.md): its first core image is
the even word `100010`. Normalizing both boundary bits gives

```math
A_k(100010)=A_{k+1}(0001).
```

It is therefore a different phase of the block family with core `0001`,
not a contradiction to the sufficient theorem. This comparison motivates
studying normalized core maps, including changes in both shell lengths.

The preceding small scalar probe (96 iterations; periods at most 12;
entry at most 24; core widths 2--4; minimum k 3) had found the same six
binary and three base-four/base-eight templates among its tested bases
2, 3, 4, 5, 6, 8, 10, 11, and 12. It was exploratory and wrote no record;
the saved symbolic experiments above replace it with stronger reproducible
evidence and an explicit parameter domain.
