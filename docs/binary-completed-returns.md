# Actual completed binary returns and a core reinjection interface

## 1. Result and limits

This note studies **completed** actual returns at exterior width seven.
It follows the frozen waiting-loop result, where infinite waiting was
already proved and identified with known binary core dynamics. Infinite
waiting completes no later return. Here the main result is an exact
interface between completed visible returns and an augmented core map:
ordinary raw-core steps continue until an upper exit; that exit undergoes
an explicitly defined reset, recovery, and prefix reinjection.

The interface includes every compatible actual carry for the specified
visible exterior path. Thirteen of its twenty prefix additions admit
both high carries, despite having the same visible endpoint blocks.
This distinction is necessary: a nonpalindromic actual return with
middle `311` of width `11` takes the same 24-addition visible walk
as the frozen prescribed return, but changes prefix carries at indices
0, 1, 3, and 5. Thus the fixed-carry recurrence
obstruction cannot automatically be applied to this visible-return map.

All statements below concern the specified width-seven exterior path.
A path leaving this interface still has a well-defined ordinary
reverse-and-add trajectory. No new infinite completed-return orbit,
all-width classification, or binary Lychrel existence theorem is claimed.

## 2. Eliminate a carry only when its inserted bit is retained

Write the full integer as

\[
N=Y2^{7+m}+M2^7+X,\qquad C=2^m.
\]

All reversals `R_m` retain the specified width, including leading zeroes.
Put

\[
\alpha=\lfloor(X+R_7(Y))/128\rfloor,\qquad
T=M+R_m(M)+\alpha=hC+U,
\]

and let `H_0=Y+R_7(X)`. The high sum is `H_0+h`. When it
overflows, the new high exterior is `floor((H_0+h)/2)` and the
inserted leading middle bit is `(H_0+h) mod 2`.

**Carry-elimination lemma.** If `H_0` is even and both choices of
`h` overflow, both choices have the same new high exterior. The
inserted middle bit equals `h`, so the new middle is exactly

\[
U+hC=T,\qquad m'=m+1.                                      \tag{1}
\]

Thus a free visible carry must be absorbed into the full middle sum;
it must not be replaced by a preferred fixed carry. Conversely, if
`H_0` is odd, changing `h` changes the halved high exterior. On a
nonoverflow it also changes the visible high exterior. These are the
forced-carry cases used below. The lemma holds at any exterior width;
we now specialize to seven.

## 3. The exact visible prefix

Let `S=(6,96)` and `K=(0,95)`, listing `(low,high)` blocks.
The twenty-step prefix is the initial part of the frozen return walk.
Define four middle operations, each evaluated with the current width:

| Operation | Domain | New middle | New width |
| --- | --- | --- | --- |
| `F_alpha` | all middles | `T=M+R_m(M)+alpha` | `m+1` |
| `Z_alpha` | `T<C` | `T` | `m` |
| `L_alpha` | `T>=C` | `T-C` | `m` |
| `P_alpha` | `T<C` | `C+T` | `m+1` |

The entire exact prefix is:

| Index | Source exterior | Operation |
| ---: | --- | --- |
| 0 | `(6,96)` | `F_0` |
| 1 | `(9,72)` | `F_0` |
| 2 | `(18,72)` | `Z_0` |
| 3 | `(27,108)` | `F_0` |
| 4 | `(54,108)` | `F_0` |
| 5 | `(81,81)` | `F_1` |
| 6 | `(22,75)` | `Z_0` |
| 7 | `(127,127)` | `F_1` |
| 8 | `(126,127)` | `F_1` |
| 9 | `(125,95)` | `F_1` |
| 10 | `(122,95)` | `F_1` |
| 11 | `(119,71)` | `F_1` |
| 12 | `(104,95)` | `L_1` |
| 13 | `(101,107)` | `F_1` |
| 14 | `(80,95)` | `L_1` |
| 15 | `(77,101)` | `F_1` |
| 16 | `(32,95)` | `L_1` |
| 17 | `(29,98)` | `F_0` |
| 18 | `(64,95)` | `L_1` |
| 19 | `(61,97)` | `P_1` |

Its target is `K`. Every `F` follows (1). The two `Z` rows require
high carry zero without overflow; the four `L` rows require high
carry one without overflow. At the last row `H_0=191`, so reaching
high block 95 requires `h=0`, inserts bit one, and gives `P_1`.
Direct substitution of each exterior gives the table. Induction in
the exact column decomposition proves necessity and sufficiency.
There are thirteen `F` rows and one `P` row, so a successful prefix
increases the middle width by exactly fourteen.

In particular its output always begins with one. This is what makes
the following core reduction apply even when the initial middle has
leading zeroes or is empty.

A full integer is a palindrome exactly when `X=R_7(Y)` and
`M=R_m(M)`. Only prefix source indices **1, 3, 7, 9** have matching
exterior blocks. Thus nonpalindromicity throughout a successful
prefix is equivalent to the four corresponding middle inequalities.
The initial `S` and final `K` are themselves nonpalindromic.

## 4. Exact core escape and reinjection

At `K`, write its leading-one middle as `M=1W`. If `W` has value
`x`, width `ell`, and `b=2^ell`, then `M=b+x`, `m=ell+1`. Set

\[
z=x+2R_\ell(x)+1-b.                                       \tag{2}
\]

If `z<0`, the first prescribed high carry fails and the trajectory
leaves the waiting/reset interface. Otherwise `0<=z<2b`, and put

\[
f=z+R_{\ell+1}(z)+1.                                     \tag{3}
\]

If `f<2b`, the actual pair is a waiting loop. Its next middle is
`1F_2(W)`, where `F_2(W)` has value `f` and width `ell+1`.
This is the existing exact raw-core conjugacy. If `f>=2b`, the pair
instead resets to `J=(0,96)` with

\[
r=f-2b,\qquad n=\ell+2.                                 \tag{4}
\]

For every such actual reset, the frozen endpoint argument gives
`r` even and `r<2^(n-2)`. Define

\[
q=r+R_n(r),\qquad t=q+R_n(q).                             \tag{5}
\]

The recovery first reaches `(3,96)` with middle `q` of width `n`,
then `S` with middle `t` of width `n+1`. Here `q<3*2^n/4`, while
`t<2^(n+1)`. The final recovery carry can be one; the inserted bit
retains it, so the full new middle is still `t`. The recovery is
nonpalindromic exactly when `q != R_n(q)`.

Now apply the twenty-operation prefix from Section 3 to `(t,n+1)`.
If a domain check fails, the trajectory leaves the specified visible
prefix. If it succeeds, discard its leading one to obtain the new
core. Equations (2)--(5) and the table define a completely explicit
partial **reinjection map** `I` on upper exits of the raw core map.

**Interface theorem.** Starting at a `K` reached by a successful
prefix, the ordinary full-integer trajectory realizes successive
visible completed returns if and only if its core follows zero or
more valid `F_2` steps, takes an upper exit, passes the reinjection
prefix, and repeats this procedure. It is nonpalindromic precisely
when each recovery and each prefix passes the stated palindrome
checks. A lower exit leaves this interface. An infinite sequence of
ordinary core steps is an infinite wait and completes no new return.

The theorem follows by composing the necessary-and-sufficient maps,
not by a finite search. It permits changing waiting gaps and changing
free carries. The unresolved infinite-return problem is therefore a
recurrence problem for this explicit core map with reinjection, not
for the unmodified raw core map alone.

A reinjection consumes 24 raw additions: two for reset, two for
recovery, and twenty for the next prefix. It increases core width
by exactly sixteen, from `ell` to `ell+16`. Including `k` waiting
loops gives `2k+24` additions and width increase `k+16`. Equivalently,
a completed `S`-to-`S` return has the same length and middle-width
increase. These identities account for inserted zeroes as well as
ones; minimal integer bit length is never substituted for middle width.

## 5. Padding cannot be moved through the whole return

For waiting middles, `E(W)=1W0` commutes with the raw waiting map
and preserves the exact exit time and branch. At a reset it becomes
zero padding: `r -> 0r0`. More generally, after `p` padding pairs,
the recovered middle is `2^p t` at width `n+2p+1`.

This does **not** give equivariance of the reinjection prefix. For
the actual reset source `M=255,m=8`, recovery and the next prefix give:

| Initial waiting padding p | Recovered S middle | Width | Next visible prefix |
| ---: | ---: | ---: | --- |
| 0 | 567 | 10 | exits at index 2 |
| 2 | 2268 | 14 | completes |
| 3 | 4536 | 16 | exits at index 14 |

The reset, recovery, and every followed prefix phase are nonpalindromic
in all three cases. The auxiliary `15/4` controls also demonstrate why
these checks must remain separate: their reset and recovery are safe,
but their subsequent prefixes encounter palindromes.
The domain itself changes under padding. Therefore the useful waiting
normalization cannot simply be reused for completed-return cycles.
Even an exact finite completed-return identity of the form
`W -> E^g(W)` would require a separate equivariance argument before
it could be iterated indefinitely. No such argument is asserted here.

The corresponding interpretation at `S` is also exact: padding its
middle by `0^p M 0^p` is the same full integer as retaining the original
middle and widening both zero-buffer exterior blocks from seven to
`7+p`. This changes how much of the actual process lies inside the
prefix. It does not keep the fixed width-seven prefix map unchanged.

## 6. Concrete controls and failed shortcuts

The following controls separate the relevant logical conditions:

- `M=311,m=11` at `S` completes the 24-addition visible return with
  no waiting loops and no palindrome. Its high carries at prefix
  indices 0, 1, 3, and 5 are one, where the frozen word has zero.
  Its seed is `25205638`, and its final middle is `905472/27`. This
  example changes the carries without changing the visible walk or
  its length. No minimum-middle claim is made.

- `M=44,m=11` at `S` completes a nonpalindromic return with one
  waiting loop. Its prefix has high carry zero at index 17, where
  the frozen carry word specifies one. The final middle is
  `8118000` at width 28. Its actual seed is `25171462`. This is a
  finite witness, not an infinite construction.
- `M=87,m=9` has no prefix palindrome and completes a visible
  return after five waiting loops, but its recovery encounters a
  palindrome. Visible compatibility alone is insufficient.
- `M=0,m=1` has prefix palindromes at all four possible phases,
  then enters a proved infinite waiting cycle. The later infinite
  wait does not undo the earlier palindrome.
- The old `1260/14` witness completes its return with no inserted
  waiting loop, ending at `3423744/30`. That output completes the
  next visible return after ten waiting loops. The next return
  fails to repeat the old fixed carry word, but need not fail the
  visible variable-gap interface.
- The actual reset source `255/8` padded twice recovers to
  `2268/14`, then completes a nonpalindromic return ending at the
  same `3423744/30`. Thus the interface includes a reset followed
  by another compatible nonpalindromic return.

During discovery, an exhaustive check of reset sources of widths
at most twelve found both prefix exits and finite completed returns;
it did not suggest a universal immediate-reset obstruction. A
separate initial-prefix probe through width fourteen found several
carry patterns rather than the single frozen pattern. These probes
motivated the carry-elimination lemma; neither negative coverage nor
carry-pattern completeness from those probes is a theorem dependency.
Their role is explicitly limited to discovery. The durable package
keeps the exact controls above and the independently checked formulas.

The route of transferring normalized waiting cycles directly to
completed returns fails at the padding calculation. The route of
applying the fixed-carry finite-return bound fails at the explicit
`311/11` alternative-carry witness. The route of using visible returns
alone fails at the `87/9` palindrome witness. None of these failures
implies that infinitely many nonpalindromic completed returns exist
or are impossible.

## 7. Independent verification and reproduction

The validator imports no `lychrelf` implementation. It constructs
complete width-seven integers, reverses their full binary words, and
adds them. It independently reconstructs the allowed high-carry sets
at every prefix row from the exterior column sums, checks the four
palindrome phases, and reads changing middles and carries from full
integer outputs.

The bounded controls include all 511 initial middles of widths zero
through eight for the prefix, and all 1,023 cores of widths zero
through nine for the extended core map. Canonical digests bind these
checks. These are implementation controls for the proved identities,
not an infinite-orbit classification. All seven complete-return controls
and eight reset/reinjection controls are independently replayed. A
proved infinite-wait status requires an exact repeated normalized
waiting state and uses the previously proved waiting equivariance;
a finite loop cap remains explicitly incomplete.

Focused tests retain the alternative carry, leading zeroes and empty
core width, palindrome compatibility, padding failure, and an explicit
incomplete cap. They also require rejection of a changed nonpalindrome
claim. Source hashes bind the new package and frozen dependencies.

```bash
python3 scripts/certify_binary_completed_returns.py
python3 scripts/validate_binary_completed_returns.py
python3 -m unittest tests.test_binary_completed_returns -v
```

All files use the new `binary_completed_returns` prefix. Previous
proof packages are unchanged. The concrete advance is a complete
actual arithmetic interface and its precise exclusions; infinitely
many nonpalindromic completed returns remain unresolved.
