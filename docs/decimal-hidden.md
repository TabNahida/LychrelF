# Exactly how many neutral histories a congruence can miss

**English** · [简体中文](decimal-hidden.zh-CN.md) · [Topic index](topics.md)

Take $2n$ copies of the [53-step growth word](decimal-projection.md), with $n\ge1$. Put $N_n=A^n-B^n$ and $K_n=A^n+B^n$. Two binary histories $s,t$ pass a test modulo $m$ if there is a **closed** path of residues solving

```math
d_i z_{i+1}=(d_i+1)z_i+11d_i(s_i-t_i)\pmod m .
```

A distinct pair never gives a legal digit join. Nevertheless all pairs in a large set can pass the old test $m=8N_n$. The maximum size is unchanged even if every modulus coprime to $K_n$ must pass simultaneously.

| Histories allowed | Maximum size | At 106 steps |
|---|---:|---:|
| Arbitrary neutral bits | $2^{32n}$ | 4,294,967,296 |
| Also flip after each gain | $2^{11n}$ | 2,048 |
| Read from decimal integers | At most $2^{11n}$ | [At least 10](decimal-packed.md) |

Only the first two maxima are proved sharp. The third row uses adjacent neutral cuts at a fixed depth per history. The numbers in the last column count histories, not starting integers.

## 1. Why the new factor is necessary

Compare the all-zero histories modified by a single one at position 0 and at position $53n$ respectively. They pass **exactly** the moduli with $\gcd(m,K_n)=1$. To see necessity, transfer the two halves to their endpoints and subtract. The only new odd divisor in the denominator is $K_n$. The numerator is a unit there because the first impulse contributes $10A/11$ times units.

For sufficiency, omit the multiplier 11 and multiply the impulse by $K_n$. With $F=10A/11$ start at $-FA^{n-1}$. The first step gives $B^n$ and the homogeneous tail ends at $FA^{n-1}$, with every division integral. Negate the path on the other half, then multiply modulo $m$ by $11/K_n$. See [the transfer](../formal/SignalLift.lean) and [the exact equivalence](../formal/SignalSwap.lean).

If $n$ is a power of two, an odd prime dividing $K_n$ gives $A/B$ order $2n$ modulo that prime. Hence it exceeds $2n$ and divides no $N_j$ for $0<j<2n$. The same incompatible pair passes arbitrary powers and products of all shorter block determinants $C^jN_j$ and all moduli through $2n$. [Lean](../formal/SignalPrimes.lean) obtains this conclusion without a prime factorization. It concerns these linear tests only.

## 2. The 2-primary information

On a cycle of $n$ blocks the linear cokernel has order $C^nN_n$. For $m=2,4,8$, form a transition matrix with entry one at $(a,b)$ if $db=(d+1)a\bmod m$, zero otherwise. Take the trace of the product over a block. [Direct evaluation](../scripts/decimal_signal.py) gives $2^{16},2^{19},2^{21}$. The last four flat steps force the terminal state to zero. Thus the product has only one possibly nonzero column, so the counts for $n$ blocks are the corresponding powers.

Kernel and cokernel have equal size over each finite coefficient group. Successive differences of the base-two logarithms count Smith factors of order at least 2, 4 and 8. The last count already accounts for the entire 2-adic valuation of the determinant. Hence the 2-primary part is

```math
(\mathbb Z/2)^{13n}\oplus(\mathbb Z/4)^n\oplus(\mathbb Z/8)^{2n}.
```

Within a fixed class modulo 8, read only the $32n$ bits immediately preceding flat steps. They separate all histories. Indeed, in the [backwards demand calculation](decimal-projection.md), entry values are even at each gain. Forward propagation gives $z_{i+1}\equiv11(s_i-t_i)\pmod{2^{r_{i+1}}}$ whenever the preceding state has the required divisibility. If the next step is a gain the exponent is positive and the left side is even. The bit difference must be zero. Before a flat step equality is already given. [This proves the injection](../formal/SignalParity.lean).

There are $2^{53n}$ histories and at most $2^{21n}$ classes. The injection forces precisely $2^{21n}$ classes of $2^{32n}$ elements each. Relabel a history by its class and its free bits. The tensor summing the triples (history, history, class) becomes a product of binary diagonal codes under these basis permutations. With sites $L,R,O$ the [ATG formula](decimal-synthetic.md) gives

```math
32n\,W(L,R)+21n\,W(L,R,O),
```

where $W$ is normalized mean width. The relabeling requires a bijection of sets, with no assumption that the original bit map is a homomorphism.

## 3. Matching the upper and lower bounds

On the doubled interval, equality of the first half's free bits and a closed test modulo 8 already force the first halves to agree. Then the old odd test modulo $N_n$ forces the remaining halves to agree by the exact odd criterion. This bounds a class by $2^{32n}$.

For attainment use histories $(s,1-s)$. [The encoder](../formal/SignalEncode.lean) chooses each free bit independently, choosing the other bits so the integral path with forcing $B^n s_i$ starts at zero and ends even. Here forcing $u_i$ means adding $u_i$ after multiplication by $(d_i+1)/d_i$. At a gain the factor of five comes from the remaining power of five. The parity before the next gain determines the bit just before it.

Subtract two constructed paths ending with difference $2h$. Multiply by $K_n$ and subtract $h$ times the integral homogeneous path from $2B^n$ to $2A^n$. The new endpoints are opposite multiples of $B^n$. Reading backwards allows division by $B^n$ everywhere, since each $d_i+1$ is prime to five. Append the negative path, then use the inverse of $K_n$ modulo any permitted $m$ and restore the factor 11. This proves [simultaneous attainment](../formal/DecimalHidden.lean).

## 4. A constraint from actual decimal inputs

If the current cut of a real number has the neutral value $(10s-1,s)$ at growth, the incoming low carry at that depth in the next addition is $1-s$. The [proof](../formal/SignalTurns.lean) starts at the outer boundary and works inward, including runs of identical neutral cuts. Consequently an observed history must flip immediately after every gain.

Under this rule, only the following eleven phases of each block in the **first** half need be compared in addition to the old test.

```text
4 11 16 18 20 22 34 41 47 50 51
```

[Track the residue modulo eight](../formal/SignalTracker.lean), the next required signed bit difference (opposite after a gain, unrestricted otherwise), and whether any difference has occurred. Start at any even residue and forbid differences at the eleven phases. Across the 54 layers there are 328 reachable states counted with their layer. A path with a difference can finish only at 3 or 5, both impossible before the next gain. Apply the old odd argument to the other half.

For the reverse bound the [53-entry table](../formal/SignalPalette.lean) copies or complements eleven independent bits. Each of the [eleven changes](../formal/SignalStencil.lean), scaled by $B$, sends zero to an even integer. Adding these paths and concatenating blocks with the homogeneous correction above proves the bound attainable. [DecimalTurns](../formal/DecimalTurns.lean) distinguishes this construction from the upper bound for real integers.

For the shortest additional divisor test and a ten-history construction in one integer, see [the 106-step examples](decimal-packed.md).
