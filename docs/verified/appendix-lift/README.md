# Replicating a finite trace at a prescribed width

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Work in any integer base `b≥2`. For `n>0` and a finite horizon `T` let
`w` be the width of `n` and `k` any upper bound on the width at time `T`.
Continue reverse-and-add even after a palindrome. The widths never
decrease, so all terms through time `T` fit in `k` places.

**Every width** `W≥w+k` admits a positive starting term with exactly
the same sequence of palindrome and nonpalindrome indicators from
time 0 through `T`. An explicit choice is

```math
y=(1+b^{W-w})n.
```

In fact the multiplier carries through the whole finite orbit. The
two copies remain disjoint and their offsets are symmetric. Reversal
preserves this form, even if a copy ends in zeros. After reversal one
can add the two disjoint pairs independently. Equality with the reversed
integer is equivalent to equality for the original term by cancelling
the positive multiplier.

**Many copies.** Pick `m` independent gaps with values from `k` through
`k+d−1` for `d≥1`, then mirror these gaps around one central gap. Choose
the central gap to give the exact requested width. For

```math
W\ge w+k+2m(k+d-1)
```

the central gap is at least `k`. Place one copy at offset 0, and one
at each successive partial sum of the gaps. The multiplier is the sum
of the corresponding powers of `b`. Its lowest `m(k+d−1)+1` digits
recover the choices of the first half. This gives an injection of all
`d^m` choices into distinct starting integers of width `W`, with identical
finite traces. The proof in `TilePattern.lean` and `TileOrbit.lean`
separates reversal and iteration. `TileGaps.lean` and `TileMany.lean`
establish the injection and the width assertion.

For example `T_10^53(10000) = 88352682264077046228625388` has 26 digits.
Consequently at least `2^m` starts of every width `W≥54m+31` reproduce
the entire first 53 steps in the sense of the indicators. This
construction with spacings at least 26 leaves out the further families
at spacing 24 identified in [the classification](../appendix-equality/README.md).
The second example `T_10^8(1000150)=88888888` supplies the six-visit
record at every width from 31. The threshold 31 here is sufficient and
need not be the least one for an individual trace.

This construction has a **fixed finite horizon**. Increasing the horizon
can increase the required width. It makes no assertion that a replicated
integer preserves avoidance forever.

```sh
python3 -I -B verify_lift.py --saved
python3 -I -B verify_lift.py
```

Both runs need the matching proof archive in the parent directory.
The saved replay checks the exported terms. The other rebuilds the
five Lean modules and compares the regenerated proofs, signatures,
axioms and negative controls with the [audit](formal_audit.json).
