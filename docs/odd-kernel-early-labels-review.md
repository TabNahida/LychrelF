# Sparse early K3 events: independent proof and controls

The exact head recurrence gives a finite, sparse set containing every
K3 label that first fails, or acquires the numerical head `b-3`, by a
specified horizon. The initial K3 carry improves the unrestricted
recurrence bound by one quarter. This is an all-parameter theorem for
odd `m>=3`, `b=2m+1`; it does not require a stationary root.

The same theorem shows that the arithmetic fixed residue `3T+1=0`
cannot be removed uniformly by a fixed number of early failure tests.
This is a limitation of that approach, not a return-cycle existence
result. The construction and proof below are independent of a large
base census or of a symbolic partition of the complete kernel domain.

## 1. Exact recurrence and initial noise

Use retained widths throughout. Put

    v=x+R_n(x),  Q(x,n)=(v+R_n(v)+1,n+1),

where Q is defined exactly when `v<b^n`. Write `A` for the outside
radial sum of x and `epsilon,eta` for the inward first and second
addition carries at the outside high column. A defined map has
`A+epsilon<=2m`, so its first outside low carry is zero. The first-sum
opposite sum is `U=2A+epsilon`. If `delta` is the second low carry
and F the final carry, the output head is

    A'=U+1-b*delta+F.

Here `delta=F` except when `A=m, epsilon=eta=0`; in that case
`delta=1,F=0`. Consequently

    A' = 2A+epsilon+1-2m*[A>=m]-chi,
    chi = [A=m and epsilon=eta=0],
    A' = 2A+q (mod 2m),  q=1+epsilon-chi in {0,1,2}.       (1)

Every defined image has `0<=A'<=2m+1`: its low digit is at most
`2m` and its new high digit is a carry bit. A subsequent first
failure therefore requires `A'` to be either `2m` or `2m+1`.
The former is not sufficient: its inner first carry may be zero.

For the initial kernel `q_T=2T(b+1)+1`, let `r=T mod m`, with
`0<=r<m`. The legal odd labels `1,3,...,2m-1` represent all residues
exactly once. Its low-first digits are

    [2r+1,2r,0] if r is odd, and [2r,2r,1] if r is even.

Thus `A_0=2r+1<=2m-1`, and the first map is always defined. Its
inward first carry is `[4r>=b]`. The only possible exceptional
case in (1) is `r=(m-1)/2`. In that case the first-sum digits are
`[m,2m-2,m]`; the second middle column is `4m-3>=b` for `m>=3`,
so `eta=1`. Therefore

    chi_0=0,  q_0 in {1,2}.                             (2)

No such restriction on later q values is assumed. For example, in
base seven the retained width-three word 1 maps to 101 at width four,
which maps to 2289 at width five, with outside head zero. The second
map has the exceptional noise zero.

The complete first-image head is

    A_1=4r+3        for 0<=r<=(m-3)/2,
    A_1=1          for r=(m-1)/2,
    A_1=4r+4-2m    for (m+1)/2<=r<=m-1.                  (3)

It never equals `2m-2`: the first branch is odd, the middle branch
is one, and the last branch is 2 modulo 4 whereas `2m-2` is zero
modulo 4. The initial head is odd as well.

## 2. Sharpened intervals

After t defined maps, iterating (1) gives

    A_t = 2^t(2T+1)+R_t (mod 2m),
    R_t=sum_{i=0}^{t-1} 2^(t-1-i) q_i.

For `t>=1`, (2) implies

    2^(t-1)<=R_t<=2^(t+1)-2.                            (4)

If map `t+1` is the first failure, its source head is `2m` or
`2m+1`. In the first case `R_t` is even and put `e=R_t/2`; in
the second it is odd and put `e=(R_t-1)/2`. For `t>=2` both cases
give

    T=-1/2-2^(-t)e (mod m),
    2^(t-2)<=e<=2^t-1.                                 (5)

The slightly smaller odd upper endpoint only strengthens (5).
At `t=1`, the only possible failure residue is `T=-1 mod m`:
the q value two gives head `2m`, while the q value one cannot
give either possible failure head. The legal label is `2m-1`.
It is only a candidate; for `m=5` it does not fail at map two.

For acquisition `A_t=2m-2`, `R_t` is even. Taking `e=R_t/2+1`
instead gives, for `t>=2`,

    T=-1/2-2^(-t)e (mod m),
    2^(t-2)+1<=e<=2^t.                                 (6)

All inverses are in the residue ring modulo odd m. Both intervals
have exactly `3*2^(t-2)` integers. Their images therefore contain
exactly `min(m,3*2^(t-2))` distinct labels.

The interval for time t embeds in that for time `t+1` by `e->2e`.
The map-two failure candidate also embeds into (5), using
`e=2^(t-1)`. Combined with the first-map exclusions, this proves:

| Event by H maps | Necessary candidate set |
| --- | --- |
| First failure, H=1 | empty |
| First failure, H=2 | `{2m-1}` |
| First failure, H>=3 | (5) with `t=H-1`, size `min(m,3*2^(H-3))` |
| Head `b-3`, H=1 | empty |
| Head `b-3`, H>=2 | (6) with `t=H`, size `min(m,3*2^(H-2))` |

These are necessary conditions, not sufficient ones. An exact trace
of all returned candidates decides the named event through H for
all K3 labels in that base. It does not decide later events or graph
edges at unrelated horizons. When the candidate count reaches m,
the filter gives no reduction.

## 3. The fixed arithmetic residue has a growing safe prefix

Assume additionally `gcd(3,m)=1`, and let `T_0` be the unique legal
odd label satisfying `3T_0+1=0 mod m`. This label is fixed by every
D4 arithmetic target permutation, whose transformed label is
`z=3T+1`. Explicitly,

    T_0=(2m-1)/3 for m=2 mod 3,
    T_0=(4m-1)/3 for m=1 mod 3.

Substitution in (5) or (6), followed by division by the invertible
factor two, gives

    3e+2^(t-1)=0 (mod m).                              (7)

The expression on the left is strictly positive. In (5) it is at
most `7*2^(t-1)-3`; in (6) it is at most `7*2^(t-1)`.
Thus, for the actual fixed-label trajectory:

* Every first `H>=3` maps is defined if `m>7*2^(H-2)-3`.
* The head `b-3` is not acquired through `H>=2` if
  `m>7*2^(H-1)`.
* The first two maps are always defined, since `T_0=-1 mod m`
  would require the impossible divisibility `m|2` for odd `m>=3`.

For every fixed H there are arbitrarily large odd m coprime to
three satisfying these inequalities. Therefore no single fixed
early-failure horizon eliminates the fixed residue in all such
bases. The argument also applies to the valuation-three subfamily
`m=1 mod 8`, but does not assert that every such base has a stationary
root. An exclusion using a horizon depending on the base, the root
length, further pairs, or an exact return target remains possible.

## 4. Implementation audit and finite checks

The independently reviewed implementation is
[odd_kernel_early_labels.py](../lychrelf/odd_kernel_early_labels.py).
It enumerates consecutive e residues by an invertible modular step,
converts residues to their unique legal odd representatives, and
switches to all residues once the interval saturates. Its large-H
branch avoids constructing an integer with H binary digits. The
early branches ensure that the remaining exponent is at least two.
Base three is handled separately with its sole possible label;
the sharpened proof above makes no claim for `m=1`.

Run the independent controls with

```sh
python3 -B scripts/review_odd_kernel_early_labels.py
```

The [machine report](../results/odd_kernel_early_labels_review.json)
distinguishes direct complete-small-kernel traces, interval/API
comparisons, and selected large fixed-residue traces. It binds this
note, the checker, and the reviewed implementation by SHA-256. It
does not replay a stationary-root census or establish universal
return-graph acyclicity.

The controls passed 3168 exact candidate-set comparisons, all 16641
kernels at odd `m=1,...,257` through horizon twelve, and 345 selected
fixed-residue traces. The complete kernel runs contain 195380 defined
maps, 713 first failures, and 2787 head occurrences. Heads are extracted
directly from the integer's low and retained high digits; in particular,
`m=17,T=3` acquires head 32 at its second map. Four fixed-residue
controls have parameters of up to 61 decimal digits and run for 32 maps.
