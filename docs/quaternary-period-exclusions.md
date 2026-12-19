# Quaternary Q has no normalized cycles of least period two or three

## 1. All-width result and remaining question

For retained-width base-four words, including the empty word, let

    h = c + R_n(c),
    Q(c,n) = (h + R_n(h) + 1,n+1), provided h < 4^n.

An outside-in radial description consists of opposite-digit sums in
`0,...,6`, followed by the central digit at odd width. Put `S=(2)` and
let `L_p` be the language of finite radial descriptions satisfying

    radial(Q^(2p)(C)) = S^p radial(C),                (1)

with every indicated Q map defined. The new result is

    L_2 = L_3 = L_1.                                  (2)

The equality holds at every finite retained width, including leading
zeros, odd centers, and the empty source. This is an exact finite carry
proof, with no numerical width cutoff.

The [normalization theorem](quaternary-auxiliary-normalization.md) proves
that every infinite finite-seed Q orbit eventually enters a cycle of
`N(Q^2(C))`, where `N` removes all exterior pairs of sum two. On such a
cycle every edge removes exactly one pair, so a cycle of period p gives
(1). Equation (2) therefore excludes least normalized periods two and
three. A cycle of either length would already satisfy the one-block
return and hence be fixed.

This does not exclude least periods four or greater, including composite
periods such as six. It does not establish that every infinite Q orbit
enters the previously known two-map language. Q remains an auxiliary
map, and no ordinary reverse-and-add existence claim follows.

## 2. Local arithmetic and composition

We use the exact paired-column relation established in
[the two-map defect proof](quaternary-auxiliary-defects.md). A state is
`q=(c,d,e,f,k)`, with four carry bits and a pending high output digit.
On input pair sum s, inward carries and output digits satisfy

    s+c = u+4c',      s+d' = v+4d,
    u+v+e = a+4e',    u+v+f' = z+4f,
    output = a+k,    next = (c',d',e',f',z).          (3)

All displayed digits lie in `0,...,3`; all carries are bits. The two
roots are exactly `(0,0,1,0,0)` and `(0,0,1,1,1)`. In particular, the
first addition's high exterior carry is zero, which enforces the Q
domain rather than admitting an overflowing first sum.

For an even source center, `close(q,empty)=k` if and only if `c=d`
and `e=f`. For an odd central digit x, closure is the output pair
`a+k` when

    2x+c = z+4d,      2z+e = a+4f,                   (4)

with valid digits z,a. Otherwise the closure is absent.

Compose `2p` copies of (3). Reading one original source pair s passes
its first output into the next copy, and so on, yielding a final pair
u and `2p` updated carry states. Each intermediate Q result has a
different width, but after the same number of outer pair columns has
been read, its remaining middle is explicitly handled in Section 3.

The final output has p more radial pairs than the source. To impose
(1), carry a queue of p pending comparison symbols, initially `S^p`.
For each source pair s, require the final emitted pair to equal the
queue's first symbol, remove that symbol, and append s. This delay
compares exactly the output `S^p C` with the source C. It also works
when the source contains fewer than p pairs: some initial twos remain
in the queue and are checked in the middle closure.

The domain, output, and subsequent Q map depend only on radial sums
and the odd central digit. Consequently no choice of a literal split
of an intermediate pair introduces an extra compatibility condition.
Consistent copies of (3), together with exact closures, reconstruct
all the actual Q additions.

## 3. Exact closure of the growing central suffix

It would be incorrect to apply the one-map closure independently to
all `2p` carry states and ignore the newly created central pairs. The
following finite procedure retains all of them.

After the original source pairs have been consumed, start with the
remaining radial suffix `(empty,x)`, where x is absent at even width
and is the original central digit at odd width. For each Q copy:

1. Pass every pair of the current suffix through (3), starting with
   that copy's saved inward carry state.
2. Apply (4), or the even closure, at the remaining middle.
3. If the input suffix had even width, append the closure as a central
   digit. If it had odd width, append the closure as its last pair and
   leave no central digit.

The suffix grows by exactly one retained digit per copy. After `2p`
copies it has p pairs and the original parity. Accept precisely when
its pairs equal the entire pending queue and its central digit equals
the original one, or is absent in the even case.

This procedure includes zero source pairs. In particular, it checks
the empty source and one-digit sources without introducing a separate
minimum-width assumption. Every accepted carry path reconstructs a
complete return (1). Conversely, the actual carries of any return
(1) pass all these tests. The finite nondeterministic graph therefore
recognizes exactly `L_p`.

## 4. The language inclusion certificate

Take the product of this graph with the frozen 41-state deterministic
recognizer for `L_1`. Its deterministic component reads the same
original source symbols. A product state consists of

    (q_0,...,q_(2p-1), pending_queue, L_1_DFA_state).

Start with all `2^(2p)` choices of Q roots, a queue of p twos, and the
initial DFA state. Exhaust every reachable state and every source
symbol `0,...,6`, continuing until no new state exists. At each state,
check all five closures: even, and odd central digits zero through
three. A counterexample would be a successful `L_p` closure whose
deterministic component rejects `L_1` with that same center.

The complete reachable graphs have the following sizes.

| p | Q copies | States | Labelled edges | Accepting center labels | Accepting outside L_1 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 4 | 2,866 | 3,586 | 22 | 0 |
| 3 | 6 | 54,836 | 65,850 | 42 | 0 |

Accepting center labels count state/center combinations, not words or
orbits. The certificate contains every reachable state, every labelled
edge, every root, and each state's full five-bit closure mask. An
independent checker reconstructs the local additions, checks every
edge and closure for completeness, and verifies reachability. Thus
zero counterexamples is an exhaustive finite-language inclusion
proof, not the result of a bounded integer search.

The producer advances the whole middle suffix through successive
layers. The checker instead removes the first Q layer recursively,
propagating each new middle pair through the remaining layers before
closing them. It imports no arithmetic from the new producer and
independently reconstructs the frozen two-map DFA.

As an independent implementation control, the checker also compares
each recognized language with direct literal column addition for all
30,812 radial sources of widths zero through ten. Each period accepts
29 of those sources. The complete per-source decision digest is
`7c3812ded762351f2aa70bf7f3676fbe9ff5832e7bac1065da056e7a39f3851d`
for both periods. This bounded control checks the graph implementation;
the exhausted carry graph establishes the all-width statement.

This proves `L_2` and `L_3` are subsets of `L_1`. The converse inclusions
use the proved padding identity

    Q(S[C]) = 1 Q(C) 1, when Q(C) exists.             (5)

If C lies in `L_1`, induction with (5) supplies every future domain and
gives `radial(Q^(2k)(C))=S^k radial(C)` for all k. In particular C lies
in both `L_2` and `L_3`. This completes (2).

## 5. Exploratory approaches that did not prove all periods

An attempted period-independent induction used local input/output
symbol graphs for the two-map transducer with its one-pair delay.
After excluding normalized sources beginning with two, the initial
class has six carry/pending states. Its only cyclic first symbols are
zero and one; the next cyclic symbol in either branch is four.

This first observation does not extend to a complete induction. At
three-symbol resolution the necessary prefix relation has nontrivial
strongly connected components

    { (0,4,1), (0,4,3) },
    { (1,4,0), (1,4,1), (1,4,2) }.

The unconstrained interior may make these prefix cycles unrealizable
at a finite center. They are therefore neither counterexamples to
period collapse nor a proof of it. A reversed, center-out carry-class
attempt also retained nontrivial symbol cycles. No sufficient
all-period invariant was obtained from these class overapproximations.

A period-four product scout was stopped at a one-million-state cap.
At interruption it had discovered 1,000,060 states with 134,364 still
unprocessed. The threshold was crossed by adding an entire outgoing
batch, explaining the small overshoot. The search was not exhausted,
so it yields no period-four exclusion and no existence conclusion.
Those numbers record the scope of the abandoned experiment; they are
not premises of the period-two and period-three theorem.

A separate arithmetic scout gives a necessary residue condition, but
does not collapse arbitrary periods. Since 4 is its own inverse
modulo 15, retained reversal satisfies

    R_n(Y) = 4^(n-1) Y (mod 15).

For a defined Q step this gives `Q(Y)=10Y+1` at even n and
`Q(Y)=4Y+1` at odd n, modulo 15. Take a literal cycle phase after
one further Q map, so its equal-width successive centers satisfy
`Q^2(Y)=1 Z 1`. Comparing both sides modulo 15 yields

    Z = 10Y       (mod 15), if n is even,
    Z = 10Y+6     (mod 15), if n is odd.

Both residue maps are idempotent. Any temporal cycle therefore has
constant residue: 0,5,10 at even width, or 1,6,11 at odd width.
The equality of residues is much weaker than equality of the finite
centers. This route supplies no additional period exclusion and is
not a premise of the carry-language proof.

## 6. Reproduction and provenance

```sh
python3 scripts/certify_quaternary_period_exclusions.py
python3 scripts/validate_quaternary_period_exclusions.py
python3 -m unittest tests.test_quaternary_period_exclusions
```

The implementation is
[quaternary_period_exclusions.py](../lychrelf/quaternary_period_exclusions.py),
and the independent checker is
[validate_quaternary_period_exclusions.py](../scripts/validate_quaternary_period_exclusions.py).
The certificate and validation record are stored under `results/`.

The frozen predecessor is `results/rigidity_checkpoint_verification.json`,
SHA-256 `7b7c56b30e906365ada7fe64fa5b09a3396b37a4327a355915a6d30965230273`.
All 1248 non-overview predecessor bindings are preserved. The carry
certificate supports the written all-width proof above; it is not a
proof-assistant formalization, an all-period theorem, or an ordinary
Lychrel existence proof.
