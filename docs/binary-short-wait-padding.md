# Three zero pairs after zero through three waiting loops

## Result and scope

Let a finite binary middle, with its specified width and with leading zeros
retained, successfully follow the operation word

```text
L1 F0 L1 P1 (L0 P1)^g L0 R1 Z0 F0.
```

For each g in {0,1,2,3}, the final middle has the form `000 W 000`.
This is an all-input-width theorem for these four individual waiting counts.
It imposes neither the preceding sixteen prefix phases nor palindrome
avoidance, so it also applies to every actual visible completed return with
one of these waiting counts. Combined with
[binary-zero-guard-prefix.md](binary-zero-guard-prefix.md), every successful
following prefix must have carry h17=1.

This does not prove padding after an arbitrary finite waiting count, exclude
longer waiting intervals, or prove infinitely many actual completed returns.
The graph certificate and independent replay are finite proofs of regular
language emptiness; finite integer controls alone are not the proof.

## Operation semantics and the exact temporal state

For width n, let C=2^n and S=x+rev_n(x)+a. All reversals retain width n.
`Fa` returns S at width n+1. `La` requires S>=C and returns S-C at width n.
`Za` requires S<C and returns S at width n. `Pa` requires S<C and returns
C+S at width n+1. `Ra` requires S>=C and returns S-C at width n+1.
Thus the inserted high digit is the actual overflow for F, one for P,
and zero for R. The four possible pairs of free F overflows are all retained.

Write T=8+2g for the number of phases. A radial state consists of three
T-bit vectors (c,d,k): the incoming low carries, outgoing high carries,
and high-digit memories at growing phases. At a phase, the current low and
high input bits are a,z. The low-column equation uniquely gives

```text
a + z + c_i = low_output + 2 * next_c_i.
```

The high-column equation enumerates every inward carry next_d_i:

```text
a + z + next_d_i = high_output + 2 * d_i.
```

Both new carries and both output digits must be binary. At a nongrowing
phase, the next phase receives the two output bits. At a growing phase it
receives low_output and the old k_i, while high_output becomes next_k_i.
This memory shift accounts for the high position added at that phase.
The final pair after all T phases is the corresponding low/high boundary
pair of the completed-return output.

These equations are necessary digit equations for every finite realization.
Conversely, concatenate any finite path of radial rows and close its center
as below. Every low and high column then satisfies the binary addition
equations, including the specified boundary carries. Reassembling each
phase's digits gives exactly its finite-width arithmetic operation. Hence
the path with center closure is sufficient, not just a relaxed carry path.

## Why the finite center is essential

After peeling input pairs, the input center has width zero or one. For each
phase, add that center to its fixed-width reversal and its current low carry.
Its outgoing carry must equal d_i. Keep the low center digits and, for a
growing phase, append k_i to its high side. Repeat through all T phases.
There are exactly three starting centers: empty, central zero, central one.
They grow by 4+g positions in total.

An open graph may have cycles without any finite accepted middle. Every
retained state and every discarded dead leaf is checked against all three
center possibilities. No inference of a finite realization is made from a
cycle alone.

## Turning the output condition into a closed finite graph

For initial width at least six, peel exactly three input pairs. During
these three rows, retain a flag recording whether any final output pair
differs from 00. Every violation of `000 W 000` reaches a flagged state.
Only flagged states are used as roots for the remaining radial graph.
The three preliminary frontier sizes and flagged-root counts are:

| g | First row | Second row | Third row | Flagged roots |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 28 | 64 | 148 | 106 |
| 1 | 76 | 344 | 860 | 678 |
| 2 | 172 | 992 | 2564 | 1866 |
| 3 | 364 | 2216 | 7836 | 5158 |

The independent validator reconstructs these roots, every transition, and
every exact center. Every reachable nondead state is retained; every omitted
target is separately proved to have no outgoing row and no accepting center.
There are no accepting centers, so no finite violating path exists.

Input widths zero through five cannot be handled by peeling three pairs.
They are exhaustively evaluated separately, including leading-zero words.
The certificate records every successful small input. The independent
validator uses whole integers with the original seven-bit exterior blocks,
then performs ordinary binary reversal and addition. In particular, the
successful case x=17 at width 5 and g=1 yields zero at width 10; the small
input cases are not dismissed as vacuous.

## Sound pruning and resource accounting

Initial unpruned experiments closed g=0 with 1658 states and g=1 with 14274.
At g=2 and g=3 the old 100000 raw-discovered-state cap was reached with
pending states. Those incomplete searches did not prove the theorem.

A state with no outgoing row and no accepting center cannot occur on any
accepted path. Discarding exactly these immediate dead leaves is therefore
sound. This is not an assumption that all unexplored states are dead.
The final producer and validator recompute the complete outgoing row and
all center tests before discarding each leaf.

The final representation caps **retained nondead states** at 100000 and
uses an 8192-entry bounded row cache. Dead leaves are not stored in a global
set. This is explicitly a different accounting unit from the earlier raw
discovery cap: more than 100000 raw targets can be examined. It is not a
100000-total-state search, nor a bound on total process memory. The retained
graphs contain respectively 349, 2150, 12308, and 56211 states. Full raw
outgoing target counts are 2630, 23810, 214626, and 1393100. Dead-leaf checks
are counted with repetition and must not be interpreted as distinct states.

The first prototype cached every distinct dead leaf, including 114252 for
g=2 and 794851 for g=3. That memory representation was discarded. The final
bounded-cache implementation replays the same mathematical closure while
retaining only nondead states and their complete rows. Certificate rows store
retained successor indices plus a digest of all reconstructed raw rows.
The digest is an integrity control; the validator recomputes the rows and
checks every omitted target, rather than treating a matching digest as proof.

## An unfinished route to arbitrary waiting counts

Let I be the exact image language of `L1 F0 L1 P1`, let W be the waiting
map, and write E(M)=`1 M 0`. The established padding identity says E commutes
with W on its domain, and reset/recovery turns E padding into zero padding.
Use the known normalized two-cycle K0={(5,3),(13,4)}, where entries
give (value,width). It is one cycle, not an exhaustive list of normalized
infinite-wait behavior. See [binary-waiting-loops.md](binary-waiting-loops.md).

A candidate forward-invariant language is

```text
L = E^*(I union W(I) union W^2(I) union W^3(I) union K0)
    union E^3(all finite waiting-state middles).
```

If the exact inclusion W^4(I) subset L were proved, E commutation and the
known normalized cycle would make L forward invariant. The four padding
theorems above would then prove padding for every finite reset following I.
This implication is conditional: the crucial all-width inclusion is open.

The simpler proposed closures using fewer than four phases fail.
`scripts/explore_binary_waiting_language.py` records explicit counterexamples
for depths one, two, and three. At depth four it checks every distinct
waiting output arising from initial input widths 2 through 18. The 429
distinct outputs all satisfy the proposed union membership. This remains
bounded evidence, not a theorem.

One subtle failed shortcut was stripping the maximum E padding and checking
only the normalized word. Membership in I need not survive normalization.
The corrected probe tries every possible stripping count zero through two;
three or more E pairs already satisfy the wildcard part of L. This distinction
must be preserved in any future exact automaton inclusion check.

An exact route would label temporal edges by their output bit pair and
append the growing finite-center output as an explicit terminal word.
The resulting nondeterministic automaton would recognize W^j(I), while
E padding prefixes the pair-symbol (low=0,high=1). Language inclusion into
the union above could then be decided by a subset-product construction.
Neither an open radial graph nor finite integer sampling substitutes for
those terminal words and a complete inclusion calculation. That construction
has not been implemented or claimed complete here.

## Reproduction

```sh
python3 scripts/certify_binary_short_padding.py
python3 scripts/validate_binary_short_padding.py
python3 scripts/explore_binary_waiting_language.py
python3 -m unittest discover -s tests -p 'test_binary_short_padding.py' -v
```

The producer uses bit-packed column equations and integer center arithmetic.
The validator independently enumerates high output digits, computes center
addition as lists of bits, and checks short examples using whole integers
with the exterior blocks. It imports no producer arithmetic. The full graph
certificate is compressed losslessly; scope flags explicitly exclude an
arbitrary-gap theorem. Earlier checkpoint files remain unchanged.
