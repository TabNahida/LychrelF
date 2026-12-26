# Growth and visits on every decimal orbit

**English** · [简体中文](README.zh-CN.md) · [Topic index](../../topics.md)

[Research guide](../../README.md) · [All appendices](../README.md#map-of-results) · [Restore before replay](../README.md#restore-a-runnable-copy)

Here the initial integer is any `n>0`. Iterate the ordinary decimal
map `x ↦ x+reverse(x)` and keep going after every palindrome. At time `t`
let `g` be the increase in canonical digit count. Let `H` count visits to
a palindrome at times 1 through `t`, and `H0` include time zero. Let `D`
count steps departing from the eight **transitions** listed below, in
the sense of using any other transition.

For all such `n,t` the Lean theorem `FourPhase.Orbit.universal` gives

```math
\begin{aligned}
D+70g&\le35t+110,\\
H+4g&\le2t+7,\\
H_0+4g&\le2t+8.
\end{aligned}
```

All three additive constants are optimal, simultaneously. At `n=9,t=5`
the terms are `9,18,99,198,1089,10890`. The increase is four digits,
there are five deviations and the two visit counts are one and two.
See `DecimalAttain.lean`. The same inequalities apply on a segment
starting at any later term by using that term as the new initial integer.

## The 196 orbit

For the specific initial value 196, at **every** nonnegative time,

```math
\begin{aligned}
2g>t&\iff t=9,\\
H+4g>2t&\iff t=9,\\
D+70g&\le35t+44,\\
H+4g&\le2t+2.
\end{aligned}
```

Both latter bounds are equalities at step 9. The values at steps 9 and
10 are 10,755,470 and 18,211,171. The second potential below vanishes
at step 10, so after that point the inequality follows for every future
time by induction. `DecimalRecord.lean` proves the finite prefix and the
inductive step. For instance a future palindrome would imply a strict
width deficit `2g<t` at that time. These implications leave the existence
of a future palindrome open. The [seventh bound](../appendix-seventh/README.md)
gives a further restriction on the number of visits alone.

## Opposing triples and two potentials

For a number of width at least three, read the high and low digits
towards the centre. Let `v=(a,b,c)` be the sums of the first three
opposing pairs, starting at the outside. Overlaps are allowed. The first
sum ranges from 1 to 18, the others from 0 to 18. This gives 6,498
triples. For the purpose of counting deviations on shorter inputs,
take missing digits as zero in each direction. The eight zero-cost
transitions are consecutive arrows on the following directed cycle.

```text
(8,12,9) → (17,5,0) → (8,13,5) → (17,6,11) →
(8,14,8) → (17,8,17) → (8,16,16) → (17,13,14) → (8,12,9)
```

Given a high carry `e=0` or `1` from the unseen interior, form the two
whole sums `L=a+10b+100c` and `R=100a+10b+c+e`. The three low digits
are the reversal of `L mod 1000` padded to three digits before reversing.
The high side is the first three digits of `R`. Write `δ=[R≥1000]` for
growth and `M` for a match of these two three-digit strings. Adding the
strings component by component gives the new triple `w`. A palindrome
always gives `M=1`. Testing both carries is a relaxation. This argument
does not assume independence of the two ends.

On all 12,996 transitions the solver supplies potentials `P∈[0,110]`
and `F∈[0,7]` satisfying

```math
\begin{aligned}
[\text{off cycle}]+70\delta+P(w)&\le35+P(v),\\
M+4\delta+F(w)&\le2+F(v).
\end{aligned}
```

The C++ search derives the prices. Python recomputes the edges using
the formulas above, checks the inequalities, and regenerates their
packed Lean representation. `DecimalAll.lean` checks all 99 smaller
integers directly, using an extension of the potentials. The Lean
kernel verifies the finite tables, their application to real digits
and the telescoping argument. A closed walk of 37 steps with 18
growths pays 35 deviations. A second closed walk of 7 steps with 3
growths pays 2 matches. Thus on this relaxed graph the coefficients
in `D≤35(t−2g)+constant` and `ΣM≤2(t−2g)+constant` cannot be reduced
uniformly. Sharpness of these slopes for ordinary integer trajectories
would require separate evidence.

## Consequences for returns with fixed ends

On a closed tape the starting and ending prices cancel. Thus `2g≤p`,
and equality forces every step onto the eight-cycle. It follows that
`8` divides the period. Combining the forced pattern with the middle
digit and carry constraints of the
[single-run model](../appendix-decimal/README.md) gives a stronger
necessary condition. At equality `72` divides `p` and `36` divides `g`.
In general the period is even, and `6∣p` implies `3∣g`.
For period 48 only growths 15, 18 and 21 survive these tests.
The [frontier calculations](../appendix-frontier/README.md) address
these cases independently. None of these shape conditions is imposed
on arbitrary integer orbits in the preceding bounds.

## Replay

```sh
python3 -I -B verify_prices.py
python3 -I -B verify_orbit.py --saved
python3 -I -B verify_orbit.py
```

The [formal audit](formal_audit.json) contains 43 targets, six damaged
proof tests and the full list of dependencies. Keep the parent proof
archive and `../appendix-decimal` in place. The [price report](prices.json)
also gives the two finite walks and checksums for the edges.
