# A test for a palindromic sum in every base

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Take `n > 0` in its canonical base-`b` expansion, `b ≥ 2`. The digits
`x_j` are read from the right and `y_j` from the left. Pad both streams
with zeros from the end of the input onwards. Set `q_j = x_j + y_j`,
including twice the central digit for odd lengths. The sum is
`T(n) = n + reverse_b(n)`.

## The rule

For $b\ge3$ the sum is palindromic exactly in these two disjoint cases.

* **Unchanged length.** All $`q_j<b`$. The addition is carry-free.
* **One extra digit.** Every $q_j$ is either 0 or $b+1$. The outside
  sum must equal $b+1$. Every output digit is 0, 1 or 2.

[Ando's Theorem 3.7](https://github.com/nkc-daiki/196-carry-asymmetry#readme)
states this criterion for $b\ge3$. This appendix supplies Lean proofs
and a [separate test for base two](#binary).

For example `56 + 65 = 121` falls under the second rule. In base 10
`196 + 691 = 887` fails both tests. One step says nothing about the
remaining infinite orbit of 196.

The proofs are `PairRule.quiet`, `overflow`, `one_step` and `output_bound`
in [PairRule.lean](PairRule.lean). For a positive starting term the
positive-time definition of avoidance is equivalent to the following
condition at **every** input along the orbit, including the starting term.
Some `q_i ≥ b` and some `q_j` is outside `{0,b+1}`. The two positions may
coincide. The strict predicate also requires the starting term to be
nonpalindromic. See `PairRule.positive` and `PairRule.strict`.

## Why the carry rule works

Write `c_j` for the incoming carry at the low end and `h_j` for the
outgoing carry at the opposite end. The successive pairs start at
`(0,g)` where `g` is the length change. If the output is palindromic,
its low digits `p_j` satisfy

```math
\begin{aligned}
q_j+c_j &= b c_{j+1}+p_j,\\
q_j+h_{j+1} &= b h_j+p_{j+g}.
\end{aligned}
```

For `g = 0` the two zero carries propagate. For `g = 1` the outside
digit is one. Induct on `p_j = c_j + h_j`. The first equation gives
`q_j = b c_{j+1} + h_j`. The second forces `c_{j+1} = h_j` since the
carries are bits, `0 ≤ p_{j+1} < b` and `b > 2`. It then gives the
induction step at the next position. Conversely put `a_j = [q_j ≠ 0]`
and `a_{−1} = 0`. In the growing case the output is `a_{j−1}+a_j`.
This is symmetric with outside digits one. The padding and the change
of length are justified in [PairWidth.lean](PairWidth.lean).

## Binary

The unchanged-length rule still holds. The growing case needs a
separate test. In `110₂ + 011₂ = 1001₂` the pair sums are `1,2,1`.
A state `s = 4c + 2h + p` consists of three bits. On `d = q_j` go
from `s` to `v = 4c' + 2h' + p'` exactly when

```math
d+c=2c'+p,\qquad d+h'=2h+p'.
```

Start at 3 and require a path eventually staying at state 0 on the
padded stream. Recover the low carries forwards and the high carries
backwards to prove sufficiency. See `PairRule.Binary.all` and
`PairRule.Binary.exception` in [PairBinary.lean](PairBinary.lean).
For finite checks eight padding columns suffice by deleting loops.

## Replay from this directory

~~~sh
python3 -I -B verify_hit.py --saved
python3 -I -B verify_hit.py
python3 -I -B verify_hits.py
python3 -I -B verify_hits.py --compiler clang++ --sanitize
~~~

The first two commands check 24 named Lean results and damaged controls.
The other two test all positive inputs of every complete width `k` with
`b^k ≤ 1,100,000` for `2 ≤ b ≤ 64`. C++ compares the rules to ordinary
integer reversal for 20,093,034 inputs. Python checks 1,215,802 of
these directly, including all binary cases. It verifies all 272 width
counts independently, using these elementary counts for `b ≥ 3`.

For `k = 2m + r`, `m ≥ 1`, `r ∈ {0,1}`, the numbers of inputs are

```math
\begin{aligned}
\text{Unchanged length}\quad &\frac{b(b-1)}{2}
  \left(\frac{b(b+1)}{2}\right)^{m-1}\left\lceil\frac b2\right\rceil^r,\\
\text{One extra digit}\quad &(b-2)(b-1)^{m-1}(1+(b\bmod 2))^r.
\end{aligned}
```

The factors count the outer pair with nonzero leading digit, the free
inner pairs and a possible center. At width one the counts are
`floor((b−1)/2)` and `b mod 2`. These counts are extra verification,
outside the formal statement. See [hits.json](hits.json) for all rows.
