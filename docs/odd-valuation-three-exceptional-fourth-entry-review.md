# Separate review of the exceptional fourth-entry obstruction

## Scope and conclusion

The [fourth-entry proof](odd-valuation-three-exceptional-fourth-entry.md)
and its producer and separate-equation checker pass a further review by
a researcher who did not author that package. The conclusion is precisely
that base 224691 has no first stationary entry at time four from retained
width 148307. This review does not assume the false fourth-predecessor
extinction statement for this base.

The [review program](../scripts/review_odd_valuation_three_exceptional_fourth_entry.py)
rebuilds the 25 local layers directly, without importing either package
implementation, and compares every stack and every final raw edge. Its
[report](../results/odd_valuation_three_exceptional_fourth_entry_review.json)
binds the reviewed files. These are finite exact computations supporting
a mathematical center contradiction, not proof-assistant formalization.

## Why the center argument applies

Assume a first entry at time four from width M=2L-1. The widths before
entry are M,M+1,M+2,M+3. The reflected first source gives a necessary
prefix edge. The penultimate prefix is P1: S would violate first entry,
and the frozen second and third predecessor exclusions remove P2 and
P3. There are therefore three inverse rows ending in P1. From outside
in, their source centers have a reflected middle digit, zero digits,
and one digit. In the order used by the certificate, the middle row
must have equal first carries and equal second carries; its pending
digit becomes the actual one-digit center of the inner row.

The first-critical reset lemma contains every complete-root chain in
the 16 saved initial stacks. It is legitimate to propagate this larger
set for exclusion. No exterior reachability assertion is needed. The
reference reaches its actual returned root after all 24 columns; no
premature stopping or unrestricted extension past the root is used.

The complete final layer has 320 stacks. Exactly 96 close the middle
empty center. Their two innermost rows have the four forms

    ((1,0,1,f,f), (0,0,h,h,168506)), f,h in {0,1}.

Thus the inner source center is z=168506, with first incoming carry
one and required outgoing carry zero. Its first addition is

    2z+1=337013=224691+112322.

The actual outgoing carry is one. Equivalently, imposing carry zero
would leave the illegal digit 337013, exceeding 224690 by 112323.
This contradiction precedes the outer reflection condition, the second
inner addition, and the last P1-to-S center. Additional constraints
cannot repair it. The full last-edge gates are useful checks but are
not required to infer emptiness once all terminal stacks are covered.

The global D4 hypothesis in the earlier fourth-entry filter selected
which horizons needed analysis. Its local center equations remain valid
for a chain already fixed to have horizon four. Using them here does
not restore that false global hypothesis.

## Exact reconstruction and negative controls

The review independently follows the ordinary pending recurrence from
(0,0,14042) to (0,0,1), requiring each intermediate pending digit in its
sharp ordinary range. It obtains the same 24 P1 outputs. For each raw
row and all sixteen next carry quadruples, it solves the integer column
equation and checks the first digits, second digit, pending digit, and
requested radial output directly. It propagates every coupled stack,
not one witness. All 2688 stack records and 928 last edges agree.

Center closure is recomputed by literal digit addition, including the
empty-center convention that the outgoing carry equals the incoming
carry. The terminal obstruction is checked on every one of the 96
middle-closed stacks. Negative controls remove a terminal stack, change
the forced center, and replace the required zero carry by one. Each
is rejected. The frozen baseline's 2346 direct non-overview bindings
and 2331 distinct paths are preserved.

```sh
python3 -B scripts/review_odd_valuation_three_exceptional_fourth_entry.py
```

No inherited symbolic product or historical test suite is replayed.
No new ordinary Lychrel construction follows from this continuation.
