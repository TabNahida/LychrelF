# Independent review of the actual fifth-entry construction

## 1. Conclusion and scope

The [actual fifth-entry package](odd-valuation-three-actual-fifth-entry.md)
constructs one fixed finite auxiliary Q source in base224691, with
retained and canonical width148308. All five Q maps are defined, and
the stationary S prefix appears for the first time exactly at time five.
The new independent reconstruction agrees with all six full-word hashes,
all five first-sum hashes, every radial prefix, every center digit, and
every specified terminal carry. No blocking finding was identified.

This supplies actual finite-trajectory sharpness of the frozen uniform
conditional entry bound five in the stationary-positive, single-critical,
valuation-three class. It is stronger than the earlier unrestricted
prefix witness, whose finite centers were not closed.

The source is an auxiliary retained-width source. These five maps do
not establish an infinite Q trajectory or an ordinary reverse-and-add
Lychrel number. Minimum-width and all-width depth statements require
the separate short-boundary exclusions and stripping argument; they do
not follow from this existence construction alone.

## 2. Exact reconstruction of the source

Set b=224691, m=112345, N=449389, L=74154, and R=74130.
The reviewer reconstructs the stationary reference from raw pending
states, starting at (c,d,k)=(0,0,1). For each candidate next high
carry D, use

    k'=b(1+d)-2k-1+c-2D,
    S_j=b(1+d)-k-1-D,

and the sharp ordinary class ranges

    A: 0<=k'<=m; B: m<=k'<=2m-2;
    C: 2<=k'<=m; D: m<=k'<=2m.

There is a unique legal successor at each step. The first return has
length74154. A separate modular coordinate check confirms the orbit
w -> -2w modulo449389, no traps, and the single critical site74133.
The producer uses modular decoding; the review does not import that
implementation or the author's validator.

The source recipe replaces exactly the25 symbols at indices74129
through74153 of S. All other symbols remain stationary. The first
replacement is7021, and the following24 are the outer inputs of the
frozen complete predecessor witness. Every replacement is saved in
the certificate as an explicit integer. Thus the recipe has no hidden
search parameter and no changing base or growing-family parameter.

For each resulting radial symbol A_j, define the low and high source
digits by floor(A_j/2) and A_j-floor(A_j/2). Since
0<=A_j<=2b-2, both are valid digits. The low halves in forward order
and the high halves in reverse order specify exactly148308 digits.
The leading digit is112344>0. This proves the claimed canonical width,
in addition to the retained-width specification.

The recipe's radial hash and complete source digit hash are reproduced
before any Q map is attempted. Merely accepting a saved digest would
not suffice; the review reconstructs the complete arrays and then hashes
them for comparison.

## 3. Why the two last-column modifications are legal

The selected frozen predecessor path ended in

    (1,0,0,0,1), (0,1,1,0,56160),
    (1,1,0,0,112235), (0,0,0,0,210162).

The new target stack is

    (1,0,0,1,2), (0,1,1,0,56160),
    (1,1,0,1,112236), (0,0,0,0,210162).

For one raw column, with source (a,d,e,f,p), target bits(A,D,E,F),
and emitted input x, the forward equations are

    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE,
    p'=u+v+F-bf,
    output=low+p.

Changing the target F from0 to1 increases only p' by one. The input,
first digits, output low digit and required output remain unchanged.
The modified pending digits2 and112236 are legal. The reviewer checks
all four last-column equations directly and verifies their input/output
coupling, rather than assuming terminal freedom guarantees closure.

These are the only changes in the chosen raw path. The independent
literal run recovers every raw boundary state of all four rows from
the actual addition carries and compares it with the frozen path,
using the two modified terminal states at the last boundary. All
4*(L+1)=296620 boundary states match. This also checks the sparse
outer-prefix overrides at boundaries74129 and74130.

## 4. Exact center carry trace

For each actual map, extract its terminal row (a,d,e,f,p) from the
full literal carry arrays. The first four rows below are ordered by
time, which reverses their order in the inverse stack. The fifth row
belongs to P1->S.

| Map | Terminal row | First center digits | First center carries | Second center carries |
| ---: | --- | --- | --- | --- |
| 1 | (0,0,0,0,210162) | [] | [0] | [0] |
| 2 | (1,1,0,1,112236) | [195634] | [1,1] | [0,1] |
| 3 | (0,1,1,0,56160) | [54122,54123] | [0,1,1] | [1,0,0] |
| 4 | (1,0,0,1,2) | [164407,216490,164406] | [1,0,0,0] | [0,1,1,1] |
| 5 | (0,0,1,0,0) | [104124,87722,87723,104125] | [0,0,1,1,0] | [1,0,0,0,0] |

Each carry list includes the incoming carry and then the carry after
every retained center digit. Its last entry is the required high carry.
These local center high carries differ from the exterior overflow of
the whole integer; the latter is checked separately.

Appending the terminal pending digits yields exactly the centers

    [],
    [210162],
    [166577,112236],
    [108246,108245,56160],
    [104122,208290,104123,2],
    [208250,175445,175445,208249,0].

Every digit is legal. In particular, the final retained zero in the
five-digit center is part of the actual containing word and is kept.
The whole final word has leading digit one.

The original row-three high second carry would be0 at the one-digit
center [210162]. The actual second sum has carry1, so the old row
fails. Likewise the original row-one high second carry0 fails the
three-digit center; the actual carry is1. The review explicitly rejects
both old choices. These are essential modifications, not harmless
reinterpretations of the old path.

As a completeness control, fixed-width whole-center integer arithmetic
recomputes the terminal filter over all448 saved stacks. It obtains

    448 ->112 ->32 ->16 ->2,

and both remaining stacks close the final P1->S center. The exact
selected one is reached by the verified path. The second local survivor
is not used as an unsupported exterior-reachability claim.

## 5. Independent full-word addition and exact first-entry time

The reviewer uses a carry classification separate from the author's
runtime functions. For the symmetric digit sum s at a position,
s<b-1 kills the incoming carry, s=b-1 propagates it, and s>=b
generates carry1. Once the next carry is fixed, the output digit is
s+incoming-b*next. Every digit equation and bound is checked.

In each Q map, the first addition starts with carry0 and finishes
with carry0, so the map is defined. The second addition starts with
carry1 and appends its exterior final carry as the new retained digit.
All five exterior second carries are1. The complete calculation covers

    2*(148308+148309+148310+148311+148312)=1483100

digit addition columns. It saves hashes of both complete carry arrays
for every map, in addition to the reconstructed full-word comparisons.

The counts of radial coordinates differing from S at times0 through5
are

    25,23,23,21,2,0.

The report records an explicit first differing coordinate at every
earlier time. At time four, the entire radial prefix is P1: only
indices74132 and74133 differ from S, each by -m. At time five, every
one of the74154 radial symbols equals S. The first occurrence is
therefore exactly five, without relying solely on a general upper bound
or on the local center gate.

## 6. Consequences that require separate premises

The frozen theorem says that actual first entry from retained width
at least2L occurs by time five, conditional on entry, throughout the
single-critical valuation-three class. The checked example lies in
that class, starts at2L, and attains time five. This establishes
sharpness for actual Q trajectories in that scope.

To prove a minimum entry-source width of148308 in this fixed base,
one additionally needs the frozen short-boundary horizon classification
and both new exclusions at width148307: horizon four and horizon five.
Any still shorter source that eventually acquires S must first pass
through width148307, because each defined Q map increases retained
width by one and S needs at least2L digits. Such a smaller source
would contradict the complete short-boundary exclusion. This reasoning
is logically separate from the explicit source construction.

An all-width growth estimate additionally needs the no-loss/recovery
theorem and the literal padding/stripping identities. With a proven
threshold B=148308 and conditional delay D=5, the natural decrement
for a stripped first occurrence is B-D=148303. This arithmetic is
consistent, but those induction premises and the final all-width theorem
belong to the separate synthesis; this review does not infer them from
hash matches or from the existence witness alone.

## 7. Reproduction and preservation

```sh
python3 -B scripts/review_odd_valuation_three_actual_fifth_entry.py
```

The [review script](../scripts/review_odd_valuation_three_actual_fifth_entry.py)
imports neither the producer nor the author validator, and runs neither.
Its [report](../results/odd_valuation_three_actual_fifth_entry_review.json)
records the complete carry checks, center trace, mismatches, mathematical
scope and source bindings. The earlier complete prefix products and
historical test suites are not rerun.

The baseline SHA256 is
`cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439`
for `results/valuation_three_five_row_checkpoint_verification.json`.
All2346 direct bindings and2331 distinct non-overview paths are checked
before and after review. Only new review files are written. The result
is a checked finite mathematical construction, not a proof-assistant
formalization or an infinite-orbit claim.
