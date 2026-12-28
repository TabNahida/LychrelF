# One central digit attains both spacing bounds

**English** · [简体中文](uniform-examples.zh-CN.md) · [Topic index](topics.md)

This supplies actual positive integers for the [minimum spacing](uniform-spacing.md) and the [minimum with a changing record](uniform-varying.md). Let $s\ge2$, $a=2^s$, $D=a-1$ and use $d$ layers. We construct one or two phases, indexed by $i$ modulo $m\in\lbrace1,2\rbrace$. Any prescribed positive number $g$ of rounds divisible by $m$ is allowed. Both inputs have width $2d+1$. The number of rounds is fixed before choosing the bases.

## 1. Slopes and the final change of phase

Set $H=a^m-1$. For one phase take the [single-group slopes](spacing-construction.md) $y_1,\ldots,y_d$. The first is $1/D$ and every slope has distance at least $1/(2D)$ from the endpoints of the unit interval. The integer turns obey

```math
y_{j+1,i+1}=a(y_{j+1,i}+y_{j,i})-L_{j,i},
\qquad L_{j,i}=2R_{j,i}+f_{j,i+1}.
```

For two phases take $d\ge2$ and duplicate the one-phase construction through $y_{d-1}$. Let $\alpha=y_{d-1}$. Choose $R=\lceil a\alpha/2\rceil$ and use turns $2R,2R+1$ at the last layer. The two values of $y_d$ are

```math
\frac{2R+1/2-a\alpha}{D}\ \pm\ \frac{1}{2(a+1)} .
```

The smaller one is at index zero. Since $0\le2R-a\alpha<2$, both lie in $[1/H,1-1/H]$. The difference has denominator $a+1$. Their sum has denominator $D^d$ because $\alpha$ has denominator $D^{d-1}$ and $2a$ is coprime to $D$. The individual denominators divide $(a+1)D^d$ since the two simultaneous equations divide by $H$. Thus their least common denominator is exactly $(a+1)D^d$.

## 2. One more layer, without charging for it

Choose $y_{d+1,i}$ by the same recurrence modulo one with $y_d$ fixed. The $H$ choices at phase zero are spaced $1/H$ apart. Multiplication by $a$ permutes the grid up to a translation. Each phase rules out at most one choice within distance strictly less than $1/(2H)$ from an integer, so at least one choice survives. These additional slopes are used only for the middle digit and the ordinary bits $R_d$.

Use aligned outgoing bits in the outer layers. Thus $C_j=R_{j-1}$ and $e_j=f_{j-1}$ with zero at negative indices. This determines all $K,L$ through layer $d-1$. The allowed bases form one residue class of step $D^d$ for one phase and $(a+1)D^d$ for two. To verify this, at each constant layer the offset is the solution of a single equation dividing by $D$. Its slope gains the full factor $D$ in its denominator. Once the preceding offsets are integral, shifting the base by the preceding modulus therefore goes through all residues of the numerator modulo $D$. At the final two-phase layer the same argument works with $H$. Either final slope gains the full factor $H$ over $D^{d-1}$, since integrality of the first offset forces the second by the forward equation. This proves existence for any chosen final $R_d$.

## 3. Keeping the middle compatible through all g rounds

For a sufficiently large base $b$ in that class take the [outer digit pairs](spacing-middle.md) after growth zero. Put the following single digit between them.

```math
\left\lfloor b\frac{y_{d,0}+y_{d+1,0}}{2}\right\rfloor .
```

In normalized units the first middle sum should be $y_{d,i}+y_{d+1,i}$. Each ordinary addition doubles a sum and subtracts twice its high outgoing bit. The recurrence for the extra slopes gives the exact sum before the next growth.

```math
a(y_{d,i}+y_{d+1,i})-2R_{d,i}
=y_{d+1,i+1}+f_{d,i+1}.
```

Reading the $s$ bits of $R_{d,i}$ most significant first gives exactly the successive high carries. Each growth leaves $y_{d+1,i+1}$ on the low side and prepends $y_{d,i+1}$ on the high side. Thus the required sum is restored for the next phase. Only the outermost two middle positions matter, including their coincidence at the initial digit. The other middle positions can affect either output by at most a carry.

Here is an explicit error bound. Put $p=(s+1)g$. Each normalized sum before growth has distance at least $1/(2H)$ from an integer. Working backwards through at most $s$ ordinary additions gives a margin of at least $1/(2aH)$ at every comparison. In digit units, an initial rounding costs less than one and the prepended high digit has error at most $6(2^d-1)+1$ by the [offset bound](cadence-limit.md). Each further step at most doubles the maximum error and adds one until a carry changes. The following sufficient condition makes twice this error plus one smaller than the margin in digit units. It also gives the margins for the outer pairs by the [backward row check](spacing-middle.md).

```math
b\ge 2^{p+s+d+12}H.
```

Take two consecutive bases in the class above this threshold. The end digits agree again at each phase return and both carry records coincide. The [Python verifier](../scripts/uniform_spacing.py) reconstructs 352 pairs and [four specific examples](../results/uniform_spacing.json). It checks ordinary integer addition and unpadded reversal as well as every carry, including in examples below the sufficient threshold.

```sh
python3 -B -I scripts/uniform_spacing.py
```
