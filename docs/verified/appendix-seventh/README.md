# A uniform upper bound of one seventh on decimal visit density

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Use the [counting convention and prefix model](../appendix-density/README.md).
The counts include visits after earlier visits. They concern a continued
orbit, with no stopping rule. For every positive decimal input and
nonnegative time the following bounds hold.

| Convention | Bound | Example attaining equality |
|---|---|---|
| Times 1 to $t$ | $7H(n,t)\le t+59$ | $n=10000$, $t=18$, $H=11$ |
| Times 0 to $t$ | $7H_0(n,t)\le t+60$ | $n=10001$, $t=17$, $H_0=11$ |

The first bound also holds on each segment of `t` consecutive outputs.
These examples make both **additive constants** optimal. Dividing by
`t` and taking the upper limit gives at most `1/7`. Whether some orbit
attains this limiting density is a separate question.

## All linear bounds in the stated range

For nonnegative integers `a,b,c` with `b ≤ 7a`, the inequality
`b H(n,t) ≤ a t + c` for all positive `n` and all `t` is equivalent to

```math
4b\le4a+c,\qquad 9b\le12a+c,\qquad 11b\le18a+c.
```

For `H₀` the equivalent conditions are

```math
b\le c,\qquad 4b\le3a+c,\qquad 9b\le11a+c,\qquad 11b\le17a+c.
```

See `FourPhase.Prefix.Numeric.classification7` in
[DecimalSeventh.lean](DecimalSeventh.lean). The inclusive proof can
feed a starting palindrome's digits to the prefix transition as virtual
pair sums with zero carry. This realizes an extra initial visit even if
no integer has that palindrome as its immediate output. The other
inequalities are proved by telescoping and bounding on the resulting
linear envelope. No hypothesis about digits far from the ends is needed.

For **196**, `Numeric.decimal196` proves $`7H(196,t)<t`$ for every
positive $t$, and $7H(196,t)+82\le t$ when $t\ge100$. The proof checks
the first 100 additions and obtains price 18 there, then applies the
same telescope. This still permits a future palindrome.

## Evidence and replay

`seventh.txt` compresses 305,704,134,738 prefixes at depth
nine into 5,081,166 leaves. Both possible incoming carries are checked
at every leaf, giving 10,162,332 local tests. The Lean table is split
by the 18 possible leading sums. [CheckSeven.lean](CheckSeven.lean)
joins the parts. The native generator is shared with the density
appendix. The Lean certificate is checked independently of the search.

From this directory, with the rest of the extracted bundle in place,

~~~sh
python3 -I -B verify_certificates.py --saved
python3 -I -B verify_certificates.py --parallel
python3 -I -B verify_seventh.py --saved
python3 -I -B build_table.py stage --jobs 4
python3 -I -B verify_seventh.py --work stage --use-table
~~~

The last two commands are the full staged build. Start with a fresh
directory name. The saved replay skips compilation but still checks
the entire export in Lean and Nanoda. Allow hours for the large terms.
