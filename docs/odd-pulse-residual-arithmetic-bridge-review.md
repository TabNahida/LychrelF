# Independent review of the budget theorem and nine raw pulse bridges

## Review conclusion and scope

The general all-history budget theorem and the nine complete finite raw
extinction certificates in
[the budgeted bridge note](odd-pulse-budgeted-finite-bridge.md) pass this
independent review. The exact sufficient budget is

    |s_t|<=S<=min((N-328)/32,(N-105)/36), N>1280,

at all usable even phases of a qualifying odd-root reference. The finite
certificates cover exactly the nine named moduli. Their exhaustiveness at
`L<=8004` comes from the separate signed-gcd classification, not from the
raw verifier itself.

I read the entire note and verifier, the saved report, and the relevant
frozen local inversion, reference decoding, four-column, and balanced-cover
arguments. I then reconstructed every recorded raw edge from the
sum-and-difference equations in a new checker. That checker imports neither
the authored direct inverter nor the frozen inversion routine. It checks
the saved source/output sets, including empty sets, against newly computed
sets, rather than only validating edges already present in the report.

## 1. The unbounded budget argument

The balanced graph theorem concerns the orbit and fixed punctured core.
It does not require the old choice `S=F(P-6)` or a lower bound on orbit
length. Its finite-base and terminal compositions require precisely

    N>=32S+328, N>=16S+252, N>=36S+105,
    3N>=16S+143.

The proposed minimum supplies the first and third inequalities directly.
The first also bounds `16S+252` by `N/2+88` and `16S+143` by
`N/2-21`. Both remaining inequalities follow for `N>1280`. No rounding
loss is hidden: the local theorems accept real S and weak size and
interval endpoints. Their parity and seed-memory congruences remain
explicitly inherited hypotheses.

The terminal audit is unchanged: P, P-2, and P-4 are excluded; an earlier
hit uses four columns, and a hit at P-6 uses three. For P=2 or 6, the
signed packing bound would give N<=40, so N>1280 ensures all required
windows exist. The difference of the two budget terms is exactly
`(N-2112)/288`, proving the stated switch at 2112. The smaller choice
`(N-328)/36` is valid on the whole stated domain.

The checker independently recalculates all eight saved rational budget
controls. The proof for arbitrary N is the algebra above, not those eight
samples.

## 2. Completeness of raw column inversion

Write a source row as `(a,d,e,f,p)` and its output as y. For a chosen
target Boolean tuple `(A,D,E,F)`, the carry equations give

    s=u+v=y-p-e+bE,
    delta=u-v=a-D+b(d-A),
    u=(s+delta)/2, v=(s-delta)/2,
    x=u-a+bA, p'=s+F-bf.

These determine every digit and input sum uniquely once the target tuple
is fixed. The independent checker enumerates E, A, D, and F and retains
all and only integral solutions with legal u, v, p, y-p, p', and x.
There is no unenumerated branch or boundary exclusion. Substitution into
the authored direct formula gives the same identity for 2x, so the two
inversion methods are algebraically consistent as well as computationally
equal on the certificate.

Starting from all four prescribed phase-two seed rows, the checker verifies
every consecutive saved frontier as a complete target set. It also verifies
every encoded edge and rejects repeated encoded edges. The reference is
reconstructed independently from

    2w=2r+c+2d+3 modulo N

and the four legal class intervals, and its multiplier is checked against
the exact formula `w_t=-3*(-2)^(t-2) modulo N`. Thus the coordinate and
output constants are checked independently of the authored decoding call.
The referenced classifier's stationary recurrence was inspected; the
separate complete arithmetic classification independently certifies the
positive two-critical odd-root arithmetic for these same nine cases.

Every preterminal frontier is nonempty; its successor at the recorded
terminal phase is empty. Consequently the reported first-empty phases are
exact for the complete outer superset, while their connection to the
original auxiliary problem remains the inherited necessary-prefix
reduction. The fact that no observed frontier is on a normalized boundary
is verified after complete enumeration and is never a filtering premise.

## 3. Exact independent audit totals

| N | First empty phase | Raw edges | Source/output sets |
| ---: | ---: | ---: | ---: |
| 6661 | 13 | 136 | 144 |
| 8389 | 14 | 176 | 184 |
| 9829 | 33 | 616 | 608 |
| 11701 | 25 | 688 | 672 |
| 20101 | 14 | 120 | 128 |
| 23269 | 14 | 120 | 128 |
| 57781 | 18 | 168 | 176 |
| 82021 | 16 | 144 | 152 |
| 484069 | 23 | 272 | 280 |
| Total | | 2440 | 2472 |

Every empty phase is at or before J-1. These are targeted checks of the
new saved certificate, not replays of an archived census or historical
test suite. The conclusion is deliberately limited to the finite cases
and the stated general memory-budget implication. Neither provides an
ordinary Lychrel number or an all-width entry theorem.

## 4. Sources and reproduction

The reviewed authored files have the following SHA256 values:

| File | SHA256 |
| --- | --- |
| `docs/odd-pulse-budgeted-finite-bridge.md` | `9cc1940bd974ffb8899f852d60e00905eccce7328fcbe2633b7a030d58980cc6` |
| `scripts/validate_odd_pulse_budgeted_finite_bridge.py` | `aa26b65c1482a0433980703916b2e3f871f392e07ab18fe8da5152e38a6ebbe4` |
| `results/odd_pulse_budgeted_finite_bridge.json` | `79cdd1c8924930016801f91357765cdf8b97ef35f7e1d42f74e65794d33c9612` |

All source hashes recorded in the authored report were checked against
the current files. The independent report additionally binds these three
files, this review, and its independent checker.

```sh
python3 -B scripts/odd-pulse-residual-arithmetic-bridge-review.py
```

No inherited source is modified, and no new mathematical claim is
inferred from a hash or a passing status alone.
