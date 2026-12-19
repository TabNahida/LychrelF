# Base 122: delayed critical-head entry is possible, but return after departure is impossible

## 1. The all-time result

Let R_n reverse exactly n base-122 digits, retaining zeros, and define

    Q(c,n) = (s+R_n(s)+1,n+1),   s=c+R_n(c)<122^n.

Use the selected 17-pair critical head from
[critical head defects](critical-head-defects.md):

    A = (119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,91,60).

A state carries A when its first 17 opposite digit sums equal A. The
following statements hold for every finite source and every defined
part of its actual Q orbit, without a source-width or time cutoff.

1. Occurrence times of A form one interval, which may be empty, finite,
   or infinite. Once an orbit leaves A, it cannot return.
2. If an occurrence exists, the initial retained width is at least 34,
   and the first occurrence is at time at most four, counting the
   initial source as time zero. Four is attained by a literal witness.
3. An infinite Q orbit with infinitely many A occurrences eventually
   follows the critical center map forever. Consequently existence of
   such an orbit is equivalent to existence of an infinite raw-core
   orbit in base 122.

The third result includes a nonperiodic orbit and an arbitrarily
nonstationary finite initial segment. It closes the proposed escape
through repeated departures from and returns to this particular head.
An infinite Q orbit that eventually avoids A remains outside these
conclusions. No infinite finite Q seed or new ordinary Lychrel number
is constructed, and universal Q termination is not asserted.

The previous late-entry counterexample remains valid. The stronger
one-map implication "a Q image with a successor carrying A already
carries A" is false in base 122. The result here allows a delay of up
to four maps and prohibits recovery after an actual departure.

The frozen predecessor is `results/structure_checkpoint_verification.json`,
SHA-256 `d00bbeb7ad1c6141a5f30bfbfe732e7a8e75446b03598ed45eff84874b951203`.
All 1315 non-overview bindings are preserved.

## 2. Exact fixed-length prefix relations

For a carry state (a,d,e,f,p), source pair sum x, and inward carry
bits a',d',e',f', the two additions give

    u=x+a-122a',          v=x+d'-122d,
    l=u+v+e-122e',        h=u+v+f'-122f.

All four displayed digits must lie in 0..121. The emitted pair sum
is l+p, and the inward state is (a',d',e',f',h). The two exterior Q
roots are (0,0,1,0,0) and (0,0,1,1,1).

For any language X of words of exactly 17 pair sums, let Pre(X) be
its full preimage under this paired-column relation, allowing every
terminal carry state. Every actual map whose source has at least 34
digits gives an edge in this relation. An unclosed relation edge need
not be realizable with a particular finite center.

Let

    A_0 = {A},             A_(j+1) = Pre(A_j) \ {A}.

Thus A_j contains precisely the prefix words admitting a necessary
j-step path into A, with A absent at the earlier vertices of that
path. This is a statement about paths in the prefix relation; actual
finite-center realization is a separate condition.

The complete language calculation gives:

| j | Number of words in A_j | A belongs to Pre(A_j) |
| ---: | ---: | --- |
| 0 | 1 | Yes |
| 1 | 49,151 | No |
| 2 | 73,728 | No |
| 3 | 327,680 | No |
| 4 | 868,352 | No |
| 5 | 0 | No |

Set H=A_0 union ... union A_4. Independently reconstructed exact
languages prove

    |H|=1,318,912,          Pre(H)=H.                  (1)

The layers can overlap; the union count is not inferred by adding
their sizes. H uses only 159 nonempty deterministic acyclic language
nodes. The certificate saves 490 nodes in total for all layers,
the basin, and the finite-boundary image calculation below.

These are finite exhaustive identities over complete languages. They
have no temporal search cap. Emptiness of A_5 also implies emptiness
of every later A_j by the defining recurrence.

## 3. Passing from prefix languages to all times

Suppose the source has width at least 34 and first carries A at time
t. Before time t every prefix differs from A, so its initial prefix
belongs to A_t. Since A_j is empty for j>=5, t<=4.

Suppose an actual occurrence is followed by departure and later
recovery. Let the first recovery follow the last preceding occurrence
by k maps, with k>=2. The prefix immediately after that preceding
occurrence lies in A_(k-1). Therefore A belongs to Pre(A_(k-1)). If
k-1 is 1 through 4, this contradicts the table; if it is at least
five, that language is empty. Thus departure is permanent. Adjacent
occurrences, corresponding to the self-loop at A, remain allowed.

Equation (1) also means that once a prefix lies outside H, no later
prefix can carry A: a putative path to A would imply membership in H
by repeated inverse closure. This implication will shorten the finite
boundary verification considerably.

None of these arguments assumes periodic time, a fixed residual
center width, or one-step backward persistence of A itself.

## 4. The short-source boundary: 356,352 candidates become eleven images

The preceding argument starts at width 34, so shorter initial sources
require an actual finite-center check. Let B be the exact width-33
Q preimage of the complete width-34 radial language H. Here H
specifies every pair of the target; no free target center remains.

The exact finite carry closure gives

    |B|=356,352,        Pre_finite,width32(B)=empty.     (2)

For clarity, the odd-center closure is not dropped. At width 33,
a source consists of sixteen paired sums and a central digit x.
After those pairs, a carry state (a,d,e,f,p) accepts x only if

    z=2x+a-122d is in 0..121,
    l=2z+e-122f is in 0..121.

Its final emitted radial symbol is l+p. These are the exact central
equations for both additions. Applying them to all of B gives an
image language I of exactly eleven full width-34 radial words.

The independent validator proves image completeness by a different
route. It constructs the union I of the eleven saved words and
verifies

    Pre_finite,width33(I)=B.                           (3)

It additionally verifies that every saved word has a nonempty finite
preimage contained in B. Ten words each have 32,768 preimages; the
eighth word in lexicographic order has 28,672. The sum is 356,352.
Q depends only on the source pair sums and central digit, so each
radial source has exactly one literal output. Equations (2)--(3)
therefore account for every possible image, including every original
digit split. There is no sample or unclosed-prefix inference here.

For a compact listing, every word below starts with

    P=(119,126,111,141,82,77,88,66).

| Suffix after P | Further Q maps until its prefix leaves H |
| --- | ---: |
| 49,114,134,172,140,129,105,16,14 | 3 |
| 49,114,134,172,140,129,105,16,44 | 3 |
| 49,114,134,172,140,129,105,16,74 | 1 |
| 49,114,134,172,140,129,105,16,104 | 1 |
| 49,114,134,172,140,129,105,16,105 | 2 |
| 49,114,134,172,140,129,105,76,136 | 1 |
| 49,114,134,172,140,129,105,76,166 | 2 |
| 109,146,72,36,49,144,197,90,121 | 1 |
| 109,206,133,127,140,53,105,122,60 | 2 |
| 109,206,133,127,140,53,105,122,120 | 1 |
| 109,206,133,127,140,53,105,122,121 | 1 |

Literal digit arithmetic verifies every indicated map and verifies
that A never appears before the exit. A canonical digit split is
sufficient for each width-34 source: Q is identical for all digit
splits with the same complete radial word. After its first map the
literal values are already identical. Every state and retained width
of these eleven short traces is saved in the certificate.

If a width-33 source is outside B, either Q fails or its width-34
prefix is outside H and cannot later reach A. If it belongs to B,
its image is one of these eleven, each of which exits H without
visiting A. Thus no width-33 source ever carries A. Every still
shorter trajectory would have to pass through width 33 before it
could acquire 17 pairs, so all initial widths below 34 are excluded.
This proves the missing boundary of the all-time theorem.

A useful warning is provided by the eighth word, W. It is exactly
the prefix in the frozen base-122 late-entry example. At width 34,
with no residual center, its next prefix is

    (119,126,111,141,82,77,88,66,109,146,72,96,171,144,75,90,181),

which lies outside H. In the earlier literal witness, W occurs at
width 36 with a two-digit center, and its successor carries A.
The same necessary prefix admits both behaviors; the finite center
cannot be replaced by the existence of an unclosed carry path.

## 5. Four maps really can be necessary

The following decimal value with retained base-122 width 38 first
enters A after exactly four actual Q maps:

    c=1190360360018713543350468898807277482598139496746634995989821496116674739295.

Its first 17 radial pairs are

    (59,64,234,18,144,16,27,188,18,160,89,57,13,112,61,129,44).

The subsequent first 17 pairs are P followed by these nine-symbol
suffixes, using P from Section 4:

| Time | Width | Suffix after P |
| ---: | ---: | --- |
| 1 | 39 | 49,114,134,172,140,129,105,16,104 |
| 2 | 40 | 109,206,133,127,140,53,105,122,120 |
| 3 | 41 | 109,146,72,36,49,144,197,90,121 |
| 4 | 42 | 109,146,72,96,171,144,75,91,60 |

The time-four suffix completes A. The full literal value-width pairs
are saved and independently replayed using digit-array additions.
Every first-sum domain inequality is checked. This proves sharpness
of the four-map entry bound; it says nothing about infinite survival
of this particular witness.

The witness was found by deterministic sampling of the exact avoiding
languages, using random seed 122004, center widths 0 through 4, and
up to 100,000 trials per chosen delay. The delay-four witness appeared
on its second trial. This discovery procedure is not part of the
proof: the saved five-state literal trace is sufficient.

## 6. Consequence for the compatible-head construction route

The frozen [critical branch law](critical-head-defects.md) proves that
Q(A[c]) retains A exactly on the critical-center domain, and then its
center follows

    h=c+R_m(c)-122^m,
    F_crit(c,m)=(121*122^m+h+R_m(h)+1,m+1),
    domain: h>=0 and h+R_m(h)+1<122^m.

If A occurs infinitely many times in an actual infinite orbit, the
one-interval theorem forces A at every time after its first occurrence.
Thus the critical center follows F_crit indefinitely. After its
first F_crit step, the center has leading digit 121. Removing that
one digit gives the exact raw-core orbit by the frozen conjugacy

    I(v,m)=(121*122^m+v,m+1),
    F_crit(I(v,m))=I(F_raw(v,m)),

with equivalent domains. Conversely, any infinite raw-core seed gives
an infinite F_crit seed through I, and the exact A padding gives an
infinite Q orbit carrying A at every time.

Therefore infinitely recurrent critical-head phases do not create
a weaker persistence problem in base 122. They are equivalent to the
raw-core problem already isolated in
[auxiliary head embeddings](auxiliary-head-embeddings.md). The separate
fixed Q-to-P head is still available in this base, but does not supply
the missing infinite Q center. Future center constructions must either
solve raw-core persistence or eventually avoid this selected A.

## 7. Failed alternatives, checks, and reproduction

A forward necessary-prefix search from A branches rapidly. The saved
reproducible scout sorts every successor and stops at 100,000 discovered
words: 63,255 were expanded, 36,745 remain pending, and 127,553 edges
were examined. Maximum discovered depth is 18. No nontrivial arrival
to A was observed. This incomplete graph proves no nonreturn theorem;
the exact backward-language extinction in Section 2 supplies that proof.
The validator does not independently reenumerate the scout, and its
counts are explicitly excluded from every mathematical conclusion.

An earlier exploratory version used set iteration rather than sorted
successors. It also stopped at 100,000 words, after expanding 63,290,
with 36,710 pending and 127,620 examined edges. The different partial
layer explains the differing counts; neither cutoff is a complete
reachable-state result. The durable sorted scout replaces this
incidental exploration for reproduction.

A complete literal scan of the 356,352 width-33 boundary candidates
also found no A occurrence within five maps; all survived those five
maps. That scan was only a control during discovery. The stronger
saved proof uses the exact eleven-word image and permanent exit
from H, with at most three further maps after entering width 34.
This avoids treating the finite five-map observation as a general
termination or nonentry argument.

The producer uses inverse paired-column equations for language
preimages and forward columns for the finite image. The independent
validator uses forward columns for all preimages, direct central
subtraction equations, inverse coverage for image completeness, and
literal digit-array arithmetic for all traces. It imports no new
producer arithmetic. The passage from the finite identities to all
widths and all times is the written argument above, not a
proof-assistant formalization.

Eight focused tests cover complete validation, small exact-image
controls, and rejection of changed layer counts, false return flags,
missing boundary images, altered literal trajectories, and unsupported
infinity assertions. Existing frozen code and documents are unchanged.

```sh
python3 scripts/certify_base122_head_basin.py
python3 scripts/validate_base122_head_basin.py
python3 -m unittest tests.test_base122_head_basin -v
```

Files: [producer module](../lychrelf/base122_head_basin.py),
[independent validator](../scripts/validate_base122_head_basin.py),
[certificate](../results/base122_head_basin_certificate.json.gz), and
[independent report](../results/base122_head_basin_validation.json).
