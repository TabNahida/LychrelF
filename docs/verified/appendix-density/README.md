# Decimal visit bounds by adaptive prefixes

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Write `H(n,t)` for the number of palindromes at times 1 through `t`
starting from a positive decimal integer. Continue applying reverse
and add even after each palindrome. Let `H₀` include time 0 too. The
corresponding Lean functions are `hits n t` and `hit n + hits n t`.
The bounds here apply at every input width and every nonnegative time.

## Sharp inequalities

In [DecimalMaximum.lean](DecimalMaximum.lean), `Numeric.window` gives
the following inequalities for the increase `h = H(n,s+t) − H(n,s)`
on **any** segment of length `t`.

```math
h\le t,\qquad 8h\le5t+12,\qquad 3h\le t+15,\qquad 6h\le t+48.
```

The first is immediate by counting. For `a,b,c` nonnegative integers
with `b ≤ 6a`, `b H(n,t) ≤ a t + c` holds uniformly if and only if it
holds on the three observations `(t,H) = (4,4), (12,9), (18,11)` of
the orbit of 10000. Necessity follows by evaluating these examples.
For sufficiency, bound the linear functional on the four pieces of the
upper envelope above. See `Numeric.classification`. The optimal additive
constants in `k H ≤ t + C` for `k = 2,3,4,5,6` are `6,15,26,37,48`.
The [next appendix](../appendix-seventh/README.md) extends this to
`b ≤ 7a` and covers time 0 as well.

## A finite certificate for unbounded widths and times

Read opposite digits from the outside in. Their sum sequence `q`
is padded by zeros past the full length. Its first entry is in 1…18
and subsequent entries are in 0…18. For a prefix of length `k` put

```math
L=\sum_{j=0}^{k-1}q_j10^j,\qquad R=e+\sum_{j=0}^{k-1}q_j10^{k-1-j}.
```

Here `e` is one of two possible incoming carries at the inner end
of the high block. The low output stream reads the low `k` digits
of `L` from the right. The high stream reads the first `k` digits of
`R` from the left, including any new leading digit. Add the two
streams pointwise to get `z`. Let `M` equal one if all compared pairs
are equal, zero otherwise. Actual orbits select one of the two
branches, even if these end blocks overlap or extend beyond the
number. A true visit always has `M = 1`.

A prefix tree partitions all inputs. Each leaf carries an integer
price in `[0,C]`. On a prefix too short to select a leaf use the
maximum in its subtree. For **both** choices of `e` the local test is

```math
bM+\mathrm{price}(z)\le a+\mathrm{price}(q).
```

Sum over steps. Intermediate prices cancel, the last is nonnegative
and the first is at most `C`. This proves `b h ≤ a t + C`.
The Lean code proves that the prefix operations agree with addition
and checks the inequalities on the entire tree. C++ constructs the
trees by refining prefixes and solving the resulting constraints.
Python reloads the text certificates, checks coverage, carries, prices
and deliberate corruptions, then checks the generated Lean data.

| File | (a,b,C) | Maximum depth | Leaves | Directed tests |
|---|---|---:|---:|---:|
| [early.txt](early.txt) | (5,8,12) | 2 | 198 | 396 |
| [third.txt](third.txt) | (1,3,15) | 4 | 3,960 | 7,920 |
| `sixth.txt` | (1,6,48) | 8 | 1,180,260 | 2,360,520 |

The last partition covers 16,089,691,302 full prefixes. Numeric
parameters, source hashes and negative tests are in
[certificates.json](certificates.json). A large text file is a
certificate for inspection by the verifier, not a list of orbit samples.

## Replay from this directory

~~~sh
python3 -I -B verify_certificates.py --saved
python3 -I -B verify_certificates.py --parallel
python3 -I -B verify_density.py --saved
python3 -I -B verify_density.py
~~~

The first two commands respectively check the saved data and also
rebuild the searches with GCC and Clang. The last two replay the
exported proof or recompile the Lean source and replay it. The largest
table can require hours. Keep the sibling appendices and proof ZIP in
place. See [statements.txt](statements.txt) for the exact signatures.
