# Exact backward languages prove padding after every finite wait

**English** · [简体中文](binary-backward-padding.zh-CN.md) · [Topic index](topics.md)

## 1. The all-gap theorem

Let `I` be the exact image of `L1 F0 L1 P1` on all finite binary middles,
with each specified width retained. Let the waiting operation be
`W=L0 P1`, and let reset and recovery be `S=L0 R1 Z0 F0`. Operations
are applied in written order. A guard means one leading and one trailing
zero, so three guards mean a word of the form `000 V 000`, of width at
least six.

**Universal three-wait theorem.** For every finite middle `M`, if
`W^3 S` is defined on `M`, its output has three zero guards. There is no
preceding-prefix hypothesis and no palindrome condition.

**Arbitrary finite-wait theorem.** For every `M` in `I` and every finite
integer `g>=0`, if `W^g S` is defined on `M`, its output has three zero
guards. Therefore every completed visible width-seven return outputs
three zero guards, regardless of its finite waiting count.

The proof uses exact inverse regular languages. The preimage of unsafe
outputs under `S` has a 28-state reduced automaton. After one and two
waiting preimages the sizes are 111 and 251. After the third waiting
preimage the language is **empty**. The remaining zero-, one-, and
two-wait bad-source languages are disjoint from `I`, as checked by
complete products of only 15, 17, and 18 states.

The conclusion resolves the arbitrary-gap output-padding question left
open in [short-wait padding](binary-short-wait-padding.md). It does not
construct or exclude infinitely many completed returns. An infinite wait
that never resets is not a completed return, and the proof does not
assert a finite upper bound on how long a successful wait can last.

Combining this theorem with the
[zero-guard prefix theorem](binary-zero-guard-prefix.md), the prefix
following **any** completed visible return, if it succeeds, has carry 17
equal to one. This removes the earlier restriction that the preceding
completed return use at most three waiting loops.

## 2. Partial operations and finite-word encoding

For a width-`n` middle `x`, let `R_n(x)` reverse exactly `n` digits, and
put `T=x+R_n(x)+alpha`, where `alpha` is zero or one. Set `C=2^n`.

| Operation | Required domain | Output value | Output width |
| --- | --- | --- | --- |
| F | all inputs | T | n+1 |
| Z | T<C | T | n |
| L | T>=C | T-C | n |
| P | T<C | C+T | n+1 |
| R | T>=C | T-C | n+1 |

The empty word is included: its value and width are both zero. Reversal
there is zero. In particular, the domain tests are still evaluated at
`C=1`; empty words cannot be handled by pretending the modulus is zero.

Use the [exact output-language encoding](binary-output-language.md):
read outer bit pairs inward, representing a pair by `low+2*high` in
`{0,1,2,3}`. Finish with symbol 4 for an empty center, 5 for a central
zero, or 6 for a central one. Every finite fixed-width binary word has
one such encoding, and no other terminal symbols follow it.

Let `U` be the language of unsafe finite outputs. In this encoding it
is the complement, within the valid finite-word language, of the words
beginning with three pair symbols zero. In particular, **every word of
width less than six is unsafe**, including zero at width four. Allowing
overlapping guards in short words would change the theorem and destroy
some of the sharpness controls below.

A five-state partial DFA for `U` remembers whether zero, one, or two
initial zero pairs have been read, or a nonzero pair has already been
seen. A third initial zero pair leads to rejection. Any earlier nonzero
pair leads to a state accepting every later valid finite completion.
Each terminal symbol leads to one terminal accepting state when the
word is unsafe. This is an exact regular description at every width.

## 3. Inverting one operation exactly

Suppose a DFA recognizes the allowed output language. Its preimage
under a partial operation is recognized by a nondeterministic product
with states `(q,c,d,k)`:

- `q` is the current state of the **output** DFA.
- `c` is the carry entering the next low input column.
- `d` is the carry leaving the next high input column.
- `k` is the stored inserted high output digit when width grows.

Initially `q` is the output DFA's start state and `c=alpha`. For `F`,
the two possible high carries `d=0,1` are both retained, with `k=d`.
For `L,R`, set `d=1`; for `Z,P`, set `d=0`. The inserted bit is one
for `P`, zero for `R`, and unused for nongrowing operations. Thus all
partial-operation domain conditions are present from the initial state.

Read an **input** pair `(a,z)`, so the input symbol is `a+2z`. Enumerate
the inward high carry `d'` and impose ordinary binary column addition:

```math
\begin{aligned}
a+z+c&=\ell+2c',\\
a+z+d'&=h+2d,\qquad h\in\{0,1\}.
\end{aligned}
\qquad\text{(1)}
```

For a nongrowing operation, the corresponding output symbol is
`ell+2h`, and the next stored state is `(c',d',0)`. For a growing
operation, the output symbol is `ell+2k`, and the next stored state is
`(c',d',h)`. Advance `q` on that output symbol; if the output DFA rejects
that transition, discard this input transition. Otherwise retain it,
labelled by the original input symbol `a+2z`.

This is the main difference from forward image construction: the
recognized output language controls transitions, while the new automaton
reads possible **source** words. No output-width range is enumerated.

### Exact terminal processing

At an input terminal, the input center has width `r=0` or `1`, and value
`x=0` or a bit. Compute

```math
T=2x+c,\qquad \lfloor T/2^r\rfloor=d.
\qquad\text{(2)}
```

Reject if the carry equality fails. Keep the low `r` output digits and,
if the operation grows, append `k` at the high end. The resulting output
center has zero, one, or two digits. Its encoding is respectively:

```text
4;  5+output_bit;  output_low+2*output_high followed by 4.
```

Advance the output DFA on this **entire** encoding. The input terminal
is accepted exactly when that output continuation ends in an accepting
state. The two-digit case must consume both symbols; testing only its
first pair would accept words without a finite center.

### Why the inverse construction is exact

For necessity, an actual finite source and its defined output supply
all input pairs, digits, carries, and output DFA states in (1). The
remaining center satisfies (2), and its literal encoded output is the
output DFA's final continuation.

For sufficiency, a finite accepted input path determines every peeled
addition column through (1). The accepted center supplies every remaining
column and equates both carry interfaces through (2). The stored high
bit handles the width increase, and the initial high carry imposes the
operation's domain. Reassembling the columns gives the exact operation
on that source word, and its output belongs to the target DFA language.
Thus the NFA recognizes exactly the partial preimage, not a relaxation.

Ordinary subset determinization and acceptance-preserving partition
refinement then give a finite DFA with the same language. The empty
language is represented by a single rejecting state with no transitions.
No conclusion is inferred from an infinite path without a terminal.

## 4. The complete backward calculation

For a partial map `F`, write

```math
\mathrm{Pre}_F(A)=\{x:F(x)\text{ is defined and lies in }A\}.
\qquad\text{(3)}
```

Set `B0=Pre_S(U)` and `B_(j+1)=Pre_W(B_j)`. Because operations are
applied in written order, preimages are computed in reverse order:
first `F0,Z0,R1,L0` for `S`, and then `P1,L0` for each wait. Consequently

```math
B_j=\{x:W^jS(x)\text{ is defined and unsafe}\}.
\qquad\text{(4)}
```

The complete sizes are:

| Backward phase | Inverted operation | Product NFA | Reachable subsets | Reduced DFA |
| ---: | --- | ---: | ---: | ---: |
| 0 | F0, last recovery | 15 | 8 | 5 |
| 1 | Z0, first recovery | 8 | 8 | 7 |
| 2 | R1, second reset step | 24 | 16 | 13 |
| 3 | L0, first reset step: B0 | 24 | 33 | 28 |
| 4 | P1, first waiting preimage | 95 | 67 | 48 |
| 5 | L0: B1 | 100 | 134 | 111 |
| 6 | P1, second waiting preimage | 280 | 205 | 132 |
| 7 | L0: B2 | 210 | 294 | 251 |
| 8 | P1, third waiting preimage | 723 | 513 | 382 |
| 9 | L0: B3 | 3 | 2 | 1, rejecting |

Every phase is complete. In particular, `B3` is empty. By (4), this
proves the universal three-wait theorem for all finite source widths.
It also immediately implies that `B_j` is empty for all `j>=3`, because
the preimage of the empty language is empty. Equivalently, in any longer
successful wait one may take its last three loops and apply the theorem
to the actual middle immediately before those loops.

The closure is therefore stronger than a bounded-gap experiment. There
is no need to compute additional backward automata, assume a regular
fixed point after a sample of gaps, or extend any integer-width scan.

## 5. The short gaps and the original prefix image

The exact 429-state automaton for `I` is frozen in the output-language
package. Form its DFA product with each of `B0,B1,B2`. A product state
is accepting precisely when both factors accept. Enumerate every
reachable pair and every one of the seven symbol transitions.

| Gap | Reachable product states | Product edges | Accepting states |
| ---: | ---: | ---: | ---: |
| 0 | 15 | 15 | 0 |
| 1 | 17 | 17 | 0 |
| 2 | 18 | 19 | 0 |

Thus `I` is disjoint from all three bad-source languages. This supplies
a short independent regular-language proof of the previously proved
short-gap padding statements. It retains all widths and all finite
centers through the two exact DFA factors.

Combining these three empty intersections with the universal `B3=empty`
result proves the arbitrary finite-wait theorem. The earlier frozen
zero-through-three-wait temporal certificates remain unchanged. Their
larger state counts reflect a different representation of the same
finite-center arithmetic, not a required amount of complexity for the
shorter backward proof.

## 6. Sharpness, nonvacuity, and actual integer controls

The universal threshold three cannot be lowered. The following inputs
all follow the indicated waiting loops and reset/recovery:

| Waiting loops | Initial middle | Initial width | Final middle | Final width | Three zero guards? |
| ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 3 | 2 | 0 | 4 | No |
| 1 | 1 | 1 | 0 | 4 | No |
| 2 | 173 | 8 | 540 | 12 | No |
| 3 | 73 | 7 | 0 | 12 | Yes |

The two-wait counterexample produces `001000011100`, with only two
symmetric zero guards. It is an actual waiting/reset/recovery path,
but its source is not in `I`; the empty product in Section 5 rules
that out. The three-wait example proves that the universal theorem is
nonvacuous. Its successive middles are

```text
73/7 -> 18/7 -> 183/8 -> 164/8 -> 458/9 -> 113/9
     -> 910/10 -> 341/10 -> 0/11 -> 0/11 -> 0/12.
```

The independent validator embeds each source into the full binary
integer with exterior `(0,95)`. It performs ordinary integer reversal
and addition and checks the prescribed exterior at every raw step,
including the switch from waiting to reset. Together with the separate
one-E-pair counterexample below, all 32 control additions are replayed.
No palindrome filter is applied.

## 7. Why this route succeeds and what it leaves open

The preceding forward-image approach produced a 6,895-state DFA after
the first waiting `L0` and reached its 100,000-subset cap on `P1`.
The proposed four-phase invariant was also refuted by a source that
enters an infinite waiting cycle. Neither result settles the outputs
of **finite** successful resets.

The backward method begins with the precise failure event and imposes
the reset/recovery domains before asking for earlier waiting states.
It therefore excludes infinite-wait cycles automatically: none can
follow a defined reset at the requested endpoint. The largest new
product NFA has 723 states, the largest reachable subset collection
has 513, and the largest reduced DFA has 382. Both frozen resource
caps remain 100,000; no cap is raised or redefined.

A preliminary backward control also checked the different statement
that three waiting loops force at least one `E(M)=1 M 0` pair. The
successive bad-source DFA sizes were 3, 4, 21, and 1 rejecting. That
control motivated a possible quantitative padding argument, but it
is not needed for the stronger fixed-three-zero theorem proved here.
The exact combined word `W^3 S` gives the stronger conclusion directly.

An attempted shortcut that one E pair before reset/recovery would
already guarantee three zero pairs is false. For example the backward
bad language `B0` intersects the one-E-padded language: the encoding
`2,3,6` is a witness. It denotes middle 30 at width five, which resets
and recovers to 24 at width seven (`0011000`), with only two guards. Therefore this
package does not infer the theorem merely by adding one zero pair to
an assumed universal two-pair recovery guarantee. The exact backward
calculation keeps the additional waiting constraints that matter.

The proven output guards force the next successful prefix carry 17,
but arbitrary waiting gaps still occur. These results alone do not
bound the number of completed returns or establish a new Lychrel
construction. The separate study of normalized waiting cycles and
quantitative guard growth remains useful for those questions.

## 8. Independent proof checking and reproduction

The producer reuses the frozen subset-construction/minimization helper.
The independent validator imports no new producer arithmetic. For each
phase it enumerates the high **output digit**, solves for its inward
carry, and builds a fresh preimage NFA. It then completely explores the
product of the NFA subset state and the claimed DFA state, checking
acceptance agreement at every pair. This verifies equality of the full
finite languages, including the explicit terminal symbols 4, 5, and 6.
It also verifies reduced DFA structure, all reachable subset counts,
each complete short-gap intersection, and the actual integer controls.

Tests compare each supported single-operation preimage, for both low
carries, against independent bit-column arithmetic through width seven.
They include empty words and short all-zero words, and reject an altered
preimage language, a false acceptance in the final empty automaton, or
a deleted intersection edge. These finite tests audit the code; the
complete language-equivalence products are the all-width proof evidence.

```sh
python3 scripts/certify_binary_backward_padding.py
python3 scripts/validate_binary_backward_padding.py
python3 -m unittest tests.test_binary_backward_padding
```

Artifacts are
[`binary_backward_padding_certificate.json.gz`](../results/binary_backward_padding_certificate.json.gz)
and
[`binary_backward_padding_validation.json`](../results/binary_backward_padding_validation.json).
All new sources and frozen prerequisites are SHA-256 bound. The previous
language checkpoint has SHA-256
`3187e9591786828b3adb47214accf26c649b581271426515879b8c96f607a444`,
and all 901 non-overview bindings remain unchanged.
