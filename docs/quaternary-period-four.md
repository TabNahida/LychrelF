# Quaternary Q has no normalized cycle of least period four

## 1. Result and its exact scope

For a retained-width base-four source C=(c,n), define

    h=c+R_n(c),
    Q(C)=(h+R_n(h)+1,n+1), provided h<4^n.

Leading zeros and the empty source are retained. A radial description lists
opposite-digit sums in 0,...,6, followed by the central digit when the width
is odd. Let S=(2), and let L_p be the language of sources satisfying

    radial(Q^(2p)(C)) = S^p radial(C),                 (1)

with every indicated Q step defined.

**Theorem.** At every finite retained width,

    L_4 = L_1.                                        (2)

Together with the [earlier period exclusions](quaternary-period-exclusions.md),
this gives L_2=L_3=L_4=L_1. The [normalization theorem](quaternary-auxiliary-normalization.md)
shows that every infinite finite-seed Q orbit eventually enters a cycle of
N(Q^2), where N removes every initial radial pair S. On such a cycle each
edge removes exactly one S pair. A cycle of period four therefore satisfies
(1), hence already satisfies the one-block return and is fixed. This proves
that a normalized cycle cannot have least period four.

Least periods at least five remain open. In particular this result says
nothing about period six merely because two and three are excluded. It does
not prove that the previously known two-map language captures every infinite
Q orbit. Q is auxiliary; there is no new ordinary Lychrel existence claim.

## 2. Exact finite graph, with no source-width cutoff

A one-Q carry state is q=(c,d,e,f,k), where the first four coordinates are
bits and k is a pending high digit in 0,...,3. For source pair sum s,

    s+c = u+4c',         s+d' = v+4d,
    u+v+e = a+4e',       u+v+f' = z+4f,
    output = a+k,        next = (c',d',e',f',z).        (3)

All digits u,v,a,z lie in 0,...,3 and every carry is a bit. The two possible
roots are (0,0,1,0,0) and (0,0,1,1,1). Their high first-addition carry is
zero, so the graph enforces the first-sum Q domain exactly.

Compose eight copies of (3). The product state consists of eight saved
carry rows, a four-symbol queue, and a state of the frozen 41-state DFA
recognizing L_1. The initial queue is (2,2,2,2); every combination of the
eight roots is included. Reading original input s sends it through all
eight rows. Its final emitted output must equal the first queue symbol.
Drop that queue symbol and append s. Advance the L_1 DFA by s as well.
This enforces the delayed comparison between Q^8(C) and S^4 C.

The queue also handles sources with fewer than four pairs. Unconsumed
initial twos remain to be checked at the center; there is no lower bound
on the source width.

Every reachable product state and every legal labelled edge are exhausted.
The search has no source-width, temporal path-length, or state-count cap.
Although a word can be arbitrarily long, it only traverses this finite
graph. Its size is:

| Quantity | Exact count |
| --- | ---: |
| Roots | 256 |
| Reachable product states | 1,094,574 |
| Labelled edges | 1,271,500 |
| States with at least one accepted center | 54 |
| Accepted state/center combinations | 78 |
| Accepted combinations outside L_1 | 0 |

These are graph-state counts, not counts of distinct integers or orbits.
The compressed certificate contains all states, edges, roots, and center
masks, allowing independent reconstruction rather than trusting aggregate
counts or the producer's termination message.

## 3. Exact central closure

An even source center closes a saved row to output digit k exactly when
c=d and e=f. For an odd central digit x, closure produces pair sum a+k
exactly when

    2x+c = z+4d,        2z+e = a+4f,                 (4)

with valid digits z,a.

Eight Q maps create four new radial pairs in the middle. Applying (4) to
each row in isolation would discard those pairs and would be incorrect.
The producer starts with the empty radial suffix and the source central
digit, if present, then advances the whole suffix through each saved row.
For each row it passes all existing pairs through (3), then applies the
appropriate even or odd closure. An even suffix acquires a central digit;
an odd suffix acquires a final pair and loses its central digit. After all
eight rows, require the four produced pairs to equal the complete queue
and the final central digit to equal the original digit, or to be absent
for an even source.

This checks five center labels at every reachable state: no digit and
central digits zero through three. It explicitly includes the empty word
and one-digit inputs. Every accepted path reconstructs actual Q additions
satisfying (1), and the actual carries of any source satisfying (1) form
an accepted path. The graph therefore recognizes exactly L_4.

## 4. From the graph to the theorem

For each accepted state/center combination, the saved L_1 DFA accepts the
same original source and same center label. This holds for all 78 such
combinations. Exhaustive graph completeness and exact closure prove
L_4 is a subset of L_1 for arbitrary source lengths.

For the reverse inclusion use the proved conditional padding identity

    Q(S[C]) = 1 Q(C) 1, whenever Q(C) is defined.      (5)

The domain and the entire Q output depend only on radial sums and the
odd central digit. If C is in L_1, then Q^2(C) has radial description S C.
Its next Q step exists by (5); repeated use of (5) supplies all future
steps and gives radial(Q^(2j)(C))=S^j radial(C) for every j. Setting j=4
proves L_1 is a subset of L_4. This completes (2).

## 5. Independent reconstruction and bounded controls

The producer stores each five-coordinate row in six bits, so eight rows
occupy 48 bits. It solves the low-column carry and loops over the two
remaining inward bits. It advances complete growing middle suffixes
forward through the eight rows.

The Python checker imports no new producer arithmetic. It reconstructs
local rows by enumerating all four inward carry bits in the previously
independent column checker. Its central algorithm removes the first Q
layer recursively. An even source closes to a digit and passes that digit
to the remaining stack. An odd source closes to an extra pair, propagates
that pair through the remaining layers, checks the first pending queue
symbol, and recursively closes the updated remaining stack. Thus it uses
a different middle traversal from the producer and never trusts the
reported terminal masks. It independently reconstructs the frozen L_1
DFA, verifies all roots and transitions, and checks reachability of every
reported state.

A separate control compares graph recognition against eight direct
literal Q additions for all 30,812 radial sources of widths zero through
ten. Exactly 29 satisfy the growth equation. Their complete decision
digest is

    7c3812ded762351f2aa70bf7f3676fbe9ff5832e7bac1065da056e7a39f3851d

as for the earlier L_2 and L_3 controls. This finite comparison checks the
implementation; the complete carry graph is the all-width proof.

Tests reject missing and extra edges, a false central closure, a missing
root, and malformed state encodings. The full independent reconstruction
is also part of the test suite.

## 6. The previously capped experiment and resource change

The earlier Python scout stopped after reaching 1,000,060 states, with
134,364 states still unprocessed. It proved no period-four statement.
This package retains that historical limitation in its original document
and completes a fresh exhaustive construction using packed carry rows and
compiled exact integer arithmetic. The full graph has 1,094,574 states.
The speed improvement changes the implementation, not the accepted
language, center conditions, or proof obligations.

No empirical state-growth estimate is used as a stopping criterion.
Termination is the exhaustion of the reachable graph, and the independent
checker verifies every state's complete outgoing edge set. No conclusion
about arbitrary p is extrapolated from p=4.

## 7. Reproduction and provenance

```sh
python3 scripts/certify_quaternary_period_four.py
python3 scripts/validate_quaternary_period_four.py
python3 -m unittest tests.test_quaternary_period_four
```

The producer requires a C++17 compiler (`g++`). It builds a temporary
executable and removes temporary output after loading the certificate.
The independent validator requires only Python and the frozen evidence.

The frozen predecessor is `results/closure_checkpoint_verification.json`,
SHA-256 `8df73a60e3c6976c4323b7decfb5fc1d8bd2edd2b246530556757fe3c26c1980`.
All 1277 non-overview predecessor bindings are preserved. This package
adds new files only. The result is a written mathematical proof supported
by a complete independently reconstructed carry certificate, not a
proof-assistant formalization.
