# A complete two-cycle waiting language and exponentially many cycles

## 1. Result and relationship to earlier work

Let `G` be the actual binary waiting map and `E(M)=1 M 0`, with literal
fixed widths and leading zeros retained. The complete set of normalized
middles satisfying

\[
G^2(M)=E(M)                                                     \tag{1}
\]

has a **48-state deterministic automaton in the folded pair encoding**.
Both applications of `G` must be defined as waiting loops. Every member
therefore waits indefinitely, as does every `E`-padded representative and
every actual waiting preimage that reaches this set. This is a complete
description of normalized two-cycles, not of every infinite wait or of
cycles with longer periods.

The automaton accepts both phases `12448819/24` and `5043233/23` of the
counterexample cycle from [the output-language note](binary-output-language.md).
It also includes all nine cycles reached in the earlier complete audit of
initial middle widths zero through twelve. Those cycles are examples of a
much larger language, rather than an exhaustive attractor catalogue.

A directly readable subfamily exhibits independent binary choices. Set

\[
H_0=0011001,\qquad H_1=1100001.
\]

For any `r >= 0` and any sequence `a_1,...,a_r` in `{0,1}`, the middle

\[
\boxed{M(a_1,\ldots,a_r)
 =1H_{a_1}\cdots H_{a_r}\,0\,(1010000)^r1}                    \tag{2}
\]

has width `14r+3` and satisfies (1). Consequently there are at least
`2^r` different normalized two-cycles having a member of width `14r+3`.
The claim is about a proved family at every parameter, not an extrapolation
from sampled trajectories. It shows why finitely listing exceptional
cycles cannot represent all infinite waiting behavior.

This work translates and reduces the already proved
[core-return carry language](core-return-automaton.md), then extracts the
branching family. It does not claim a new ordinary Lychrel construction,
a classification of arbitrary binary trajectories, or literature novelty.

## 2. The actual map and its exact quotient

For a middle `M` of width `m`, let `C=2^m` and let `R_m` reverse exactly
`m` bits. Put

\[
U=M+R_m(M)-C,\qquad V=U+R_m(U)+1.
\]

A waiting loop is defined exactly when `U>=0` and `V<C`; its output is

\[
G(M,m)=(C+V,m+1).                                             \tag{3}
\]

The [waiting-loop proof](binary-waiting-loops.md) establishes
`G(E(M))=E(G(M))` with equivalent domains. Normalization `N` strips all
available `1...0` pairs, so this identity is an exact partial-map quotient.
If a normalized orbit returns after `p` loops, removing `g` pairs, its
width balance is `p=2g`. A normalized fixed point is impossible because
each loop changes width parity. A normalized two-cycle has exactly one
absorbed pair and is therefore equivalent to (1).

For completeness, every normalized waiting image begins and ends with
one. To see this, complement `U` at width `m`, writing `t=C-1-U`.
The complement of `V` is

\[
C-1-V=t+R_m(t)-C.
\]

This is the remainder of an overflowing reverse-and-add. Its incoming
carry is zero and outgoing carry one. At a mirrored bit pair, equal
raw sums imply that stripping a leading-zero/trailing-one pair leaves
these outside carries unchanged. At the first nonstrippable pair, the
low digit is zero and the high digit is zero or one. All pairs cannot
be removed: the central carry would otherwise be both zero and one;
the one-bit center gives the same endpoint conclusion. This is the
binary specialization of the [endpoint lemma](core-endpoint-dynamics.md).
Complementing back gives `V=E^a(Q)` with `Q` nonempty and odd. Hence
`G(M)=1 E^a(Q)=E^a(1Q)`, whose normalization is `1Q` and begins and ends
with one. This includes initially leading-zero middles.

It follows that every normalized cycle member has the form `M=1W`,
where `W` is odd and has a specified positive width. Writing `x` for
its value, `ell` for its width, and `b=2^ell`, the exact conjugacy is

\[
z=x+2R_{\ell}(x)+1-b,\qquad
F(x)=z+R_{\ell+1}(z)+1,\qquad G(1W)=1F(W).                    \tag{4}
\]

Definedness requires `0<=z,F(x)<2b`. Equation (1) is thus equivalent to

\[
F(F(W))=1W0,                                                 \tag{5}
\]

with both intermediate width constraints retained. An empty `W` cannot
return: its first image is `1`, whose next image exceeds its width. This
also follows from the empty-core calculation in the frozen core proof.

Finally, (1) and padding commutation imply inductively

\[
G^{2j}(M)=E^j(M),\qquad
G^{2j+1}(M)=E^j(G(M)),\quad j\ge0.                           \tag{6}
\]

All these maps are defined. At the fixed exterior `K_w`, `w>=3`, the
two physical reverse-and-add phases have the same unequal endpoint
witnesses as in the waiting-loop note, and no palindrome occurs.

## 3. Converting the existing complete carry graph

The frozen core graph recognizes (5) by four column equations for
`z,f,y,g` and all their width bounds. Its state is

```text
(previous_low_w, previous_high_f,
 c_low, c_high, d_low, d_high, e_low, e_high, h_low, h_high).
```

In base two it has 128 reachable states and 170 directed labeled edges.
The producer uses the frozen digit-free recurrence; the independent
validator enumerates binary digits and carries in the original four
column equations. The graph is exhausted, with no width cutoff or
unfinished state-budget branch.

The important encoding detail is the one-column offset. The core graph
first consumes the least significant digit `w_0`. Its next edge consumes
`(w_1,w_(ell-1))`, then `(w_2,w_(ell-2))`, and so on. Adding the leading
one of `M=1W` makes these precisely the ordinary outside-in pairs of the
middle after its initial pair `(low,high)=(1,1)`.

Use pair symbol `low+2*high` in `{0,1,2,3}`. Symbols `4,5,6` terminate
the word with an empty, zero-bit, or one-bit center respectively.
Create an NFA as follows:

1. An initial symbol `3` selects any original initial carry state with
   `w_0=1`. The other initial state is omitted because roots are normalized.
2. Each original edge with digits `(low,high)` becomes an edge labeled
   `low+2*high` to its original target.
3. An original odd-core center becomes an empty-middle-center terminal
   `4`. An even-core center edge supplies the unpaired middle digit and
   instead gives terminal `5+low`; its duplicated central digit is not
   consumed as a pair.

The second center rule is necessary. Feeding that last duplicated digit
through a usual pair transition would incorrectly add a bit and would
recognize the wrong finite language.

The resulting NFA has 130 states, including its start and terminal. Its
complete subset construction has 90 reachable subsets; trimming and
minimization give 48 states, counting the start and terminal while
representing the rejecting sink by `-1`. The validator checks complete
NFA/DFA language equivalence, reachability, coaccessibility, and pairwise
distinguishability. Thus the stated state count is minimal under this
partial-DFA convention. A total DFA would include one additional sink.

The language of all padded representatives is obtained by a self-loop
with symbol `2` at the initial state, before the first `3`: each such
pair is exactly `E`. This recognizes exactly all fixed-width middles
satisfying (1), including nonnormalized representatives. This is regular
in the folded encoding. No ordinary left-to-right regularity is asserted.

## 4. The independent-choice family

Let `q` be the deterministic state reached after the initial pair `3`.
Two different seven-pair words both return to `q`:

```text
u = 0 0 2 2 1 0 3
v = 2 2 0 0 1 0 3.
```

The state `q` accepts the central zero terminator `5`. Therefore every
encoded word `3 (u|v)* 5` is accepted. These are explicit paths in the
complete independently checked DFA, so the path concatenation proves
the assertion for arbitrarily many block choices.

Both paths have low-bit sequence `0000101`. Their high-bit sequences
are respectively `0011001` and `1100001`. Unfolding from the outside
toward the center gives exactly (2): the low sequence is reversed on
the right, producing a copy of `1010000` for each chosen block.

At fixed `r`, different binary choices produce different high blocks
and hence different middles. Each middle has odd width `14r+3`, whereas
the other normalized phase of a two-cycle has even width. Thus two
different middles in this family cannot name the two phases of one
cycle; they represent different cycles. This proves the `2^r` lower
bound without dividing by two. For `r=0` the word is `101`. At `r=1`
the two middles are `78497/17` and `115361/17`.

## 5. Use as an infinite-wait basin and limitations

Call the padded two-cycle language `T`. The padding identity and (6)
show that `G(T)` is contained in `T`. One algebraic check is

\[
G^2(G(M))=G(E(M))=E(G(M)).
\]

For every fixed `k>=0`, the exact defined preimage `G^{-k}(T)` is also
a sufficient infinite-wait set. These preimages can be obtained by
composition with finite waiting transducers, without enumerating cycle
widths or listing only selected phases. This note supplies `T` itself;
it does not assert that the union of all preimages is regular, that its
closure computation stabilizes, or that every infinite wait enters `T`.

The failed four-phase closure used only the smallest known cycle.
Replacing that finite exception set by `T` covers the new witness cycle
and supplies a reusable complete target for all two-cycle basins. It
does not by itself prove the repaired closure, arbitrary-gap padding,
or coherent infinitely many completed returns. The original witness's
reachability through the earlier sixteen prefix operations remains
unasserted.

## 6. Reproduction and evidence boundaries

The certificate records the entire carry graph, NFA, minimal DFA,
branching paths, known cycle members, finite width counts, and exact
arithmetic controls. The independent validator imports no package or
producer code. It rebuilds all carries, checks full language equivalence
including both center parities, and replays every initial middle through
width twelve against two direct waiting applications. These finite
controls supplement the all-width carry-language proof.

The prior checkpoint and its 901 non-overview hash bindings are preserved.
No old source is changed and no prior search cap is raised.

```bash
python3 scripts/certify_binary_waiting_attractor.py
python3 scripts/validate_binary_waiting_attractor.py
python3 -m unittest tests.test_binary_waiting_attractor -v
```

The result files are
`results/binary_waiting_attractor_certificate.json` and
`results/binary_waiting_attractor_validation.json`.
