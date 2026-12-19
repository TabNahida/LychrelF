# Independent review of minimum width in base 3507 and a general boundary criterion

## 1. Result and scope

The [short-entry theorem](odd-higher-valuation-short-entry.md) passes
independent mathematical and complete-language review. In base 3507,
the exact minimum initial retained width from which the stationary word
S can ever occur is 1391=2L-1, where L=696. A literal source with
nonzero leading digit first enters after four maps. Every defined
iterate of outside S-depth d>=1 from initial width n satisfies

    n>=1391+1388(d-1).

The all-width conditional entry bound is four, and loss followed by
recovery is impossible. The result is specific to this base. It disproves
extension of the valuation-two minimum 2L to all higher valuations;
it does not give a uniform higher-valuation theorem, arbitrary auxiliary
termination, or a new ordinary Lychrel construction.

The [independent checker](../scripts/validate_odd_higher_valuation_short_entry.py)
reconstructs the complete new finite languages, every exact count, and
all literal digit additions. Its [report](../results/odd_higher_valuation_short_entry_validation.json)
binds the new certificate and frozen dependencies. No new producer
implementation is imported, and no historical prefix product or test
suite is rerun.

## 2. The unrestricted prefix conclusion

The frozen independent report proves the complete necessary exclusions

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^4(P1)=empty.

These are full inverse-prefix languages with both roots and all terminal
carries, not languages restricted to avoiding S. The complete interval
classification leaves only S,P1,P2,P3 as the penultimate word of a
two-edge chain into S. In a five-edge chain into S, the penultimate
word has four incoming edges. Every nonstationary option therefore
contradicts one of the exclusions above, after discarding the necessary
number of earliest edges. The penultimate word is S.

Any actual source of width at least 2L gives a necessary edge at every
subsequent time. A first entry later than four would supply five final
edges whose penultimate word was not S, a contradiction. The same
unrestricted conclusion forbids loss and later recovery: choose the
first recovery after departure and prepend stationary self-edges when
the segment has fewer than five edges. Its penultimate word is again
not S. This padding argument is valid for the necessary relation and
does not assert that the prepended segment has an actual finite center.

## 3. Why the complete finite calculation excludes all later entries

For a source X of width 1391, reflection of its central digit into a
synthetic pair gives a necessary edge X*->Y for its first image Y of
width 1392. Conditional entry from Y takes at most four maps, leaving
only entry times one through five from X. Reflection makes the fifth
time a full five-edge chain; the unrestricted conclusion excludes it
as a first entry.

The universal short-boundary lemma excludes times one and two. At
time three, X*->Y->Z->S has a nonstationary penultimate interval Z
with a twofold predecessor. P2 is impossible. P1 and P3 both have
odd total interval length, so every path into them has a_L+d_L odd.
The actual source Y has width 2L and an empty center, which requires
a_L=d_L. Thus time three is also impossible. Every width-1391 source
that ever enters first does so at time four.

The complete width-1395 target contains S followed by every pair sum
and every middle digit. Its 24594591 radial words cover every actual
S occurrence at that width. Four exact actual pullbacks give a nonempty
language at width 1391; a fifth gives the empty language at width 1390.
If a width-1390 source ever entered, its width-1391 image would first
enter four maps later, contradicting that fifth empty pullback. Every
smaller width must cross 1390 before it can contain S. This proves
the minimum-width exclusion for all future times, using the prefix
theorem to reduce the time horizon; finite checking alone would not.

The argument only needs the new five-pullback record plus the frozen
structural exclusions. Separate complete controls for entry horizons
one, two, and three confirm the short-boundary and parity deductions.

## 4. The actual central obstruction at the fourth horizon

At first-entry time four, the penultimate interval can only be P1,
because it has three predecessors, excluding P2 and P3. The source
of the edge into P1 now has width 2L+1. Its single center digit can
legally support odd terminal first-carry parity.

The independently replayed witness makes this precise. At time two,
the center is 871, first carries are (a,d)=(1,0), second carries
are (e,f)=(0,0), and the pending digit is 1. The central equations are

    u=2*871+1-3507*0=1743,
    v=2*1743+0-3507*0=3486.

Both digits are legal. Appending the pending digit gives [3486,1].
Thus a+d=1 is compatible with this actual one-digit center. The
empty-center parity contradiction at horizon three cannot be applied
at horizon four.

The complete source has 695 radial pairs and middle digit 206. Its
opposite-digit sums determine the first addition independently of their
legal splitting. The selected split yields leading digit 1751, so the
retained width 1391 equals the ordinary digit length initially. The
checker reconstructs that split and then adds every digit and its
reversal, first with incoming carry zero and then with incoming carry
one, rejecting first-sum overflow. It compares every saved next digit.

All four literal maps, five saved states, and 11140 digit-addition
columns agree. The S-prefix flags are exactly false,false,false,false,true.
At times one through four the centers relative to the full L-pair
prefix are [], [871], [3486,1], and [3468,3468,1]. The penultimate
radial word independently equals P1. Nonempty necessary prefixes alone
would not establish these actual finite-center facts.

## 5. Independent language reconstruction

The checker uses the frozen independent stationary recurrence and
sum/difference raw-column engine. Its pullbacks use the frozen independent
iterative subset traversal, which constructs all NFA subsets forward
by pair depth and interns the accepted languages backward from the
center. It does not use the author's postorder traversal or recursive
predecessor and cardinality methods.

The canonical importer checks backward edges, distinct sorted symbols,
consistent lengths, uniqueness, and reachability of every saved node.
Every saved root is compared against the independently reconstructed
root, and every exact word count is compared. The free target symbols
are rebuilt from their full digit and pair-sum ranges. Both exterior
roots and every legal raw carry remain allowed. Even source widths
use a=d and e=f; odd widths enumerate all legal middle digits with
the two exact center equations. No center is selected to make an
empty-language result hold.

There are four complete language records, fifteen saved roots, and
eleven actual pullbacks. Their certificates contain 7841 nodes. The
nonempty width-1391 language also independently accepts the saved
literal source, and its lexicographically first word equals that source.
Mutation checks reject an omitted fifth pullback, omitted third short
horizon, changed source width, changed full-language count, and changed
literal center digit.

## 6. A reusable boundary-language criterion

The following proposition separates necessary-prefix lifetimes from
actual finite-center closure. It can be used with any valuation and
any number of critical sites for which its premises have been proved.
It does not assume those premises automatically hold at higher valuation.

Let S have L pairs and put M=2L-1. Assume:

1. Every complete (D+1)-edge necessary chain ending in S has its
   penultimate word S, with D>=1.
2. Actual maps from widths at least 2L give necessary edges; the
   reflected width-M source gives one such edge into its first image.
3. S has a necessary self-edge, and the exact stationary padding
   identity carries defined actual maps of the residual center while
   S persists.

The first premise can be obtained from an exhaustive finite collection
of nonstationary interval words P: if each has Pre^delta(P)=empty,
take D=max delta(P). The two-edge interval classification then proves
the unrestricted (D+1)-edge conclusion. With no nonstationary options,
take D=1. Avoiding-only lifetime bounds
are insufficient for this deduction and the no-recovery step.

By the same reflection argument as above, every width-M source which
ever enters does so in at most D maps: from its first image the bound
is D, and the possible (D+1)st time is excluded by the reflected chain.
For h=1,...,D, let T_(M+h) be the complete actual target language of
all width-(M+h) words with prefix S. Define

    E_M = union over h=1,...,D of Pre_actual^h(T_(M+h)).

This finite union is exactly the language of width-M sources that ever
enter S. Later undefined maps do not matter: a source qualifies as soon
as its particular h-map prefix is defined and reaches the target.
It would be invalid to replace this union by only T_(M+D)'s pullback
without also proving continuation from every earlier occurrence to
time D. In base 3507 this issue is avoided because times one through
three are impossible, so only h=4 remains.

For each n<M define E_n=Pre_actual(E_(n+1)) using exact source
width n. Since no word this short already contains S, E_n is exactly
the set which ever enters, by induction on the gap to M. If E_B is
nonempty and E_(B-1) is empty, with 1<=B<=M, then B is the exact
minimum initial width. If E_M itself is empty, the minimum is 2L,
attained by a legal stationary word at time zero. This is an exact
finite-language reduction; computational feasibility is a separate issue.
If width zero is admitted and E_0 is nonempty, the minimum is zero;
the positive decrease condition below cannot hold for that case.

For a certified minimum B, put

    D_star = D + max(0,2L-1-B),
    c = 2L-D_star.

Every entering initial width has first-entry time at most D_star:
widths at least 2L use D, and a shorter source crosses M in at most
M-B maps before using the bound there. The unrestricted prefix
conclusion excludes loss and recovery after entry. If c>0, stripping
at first entry reduces the residual initial width by at least c.
Strong induction therefore gives the all-width theorem

    S-depth>=d>=1 implies n>=B+c(d-1).

For B<=M the positivity requirement is B+1>D. If it fails, these
premises do not give a positive width-decrease induction. In base
3507, B=M=1391 and D=4 give c=1388. In the valuation-two completion,
E_M is empty, B=2L, D=3, and c=2L-3.

Terminal parity is one useful sufficient filter on the finite union.
At boundary first-entry horizon three, the edge into the penultimate
interval comes from width 2L, so odd total selected interval length
contradicts empty-center first-carry closure when m is odd. At horizon
h>=4 its source center has h-3 digits. Those actual center equations
must be checked; terminal parity by itself no longer forces emptiness.
With two critical sites the parity is that of the sum of both selected
lengths, so two odd intervals can yield even parity. Full interval
classification and predecessor exclusions must precede this filter.

## 7. Width induction and preservation

For base 3507 the d=1 case is the exact minimum-width theorem. At
first entry j<=4, stripping S leaves residual width

    n'=n+j-1392<=n-1388<n.

No recovery makes the stripping valid through a selected later S
occurrence. At depth d>=2 the residual has depth at least d-1;
induction on initial width gives n'>=1391+1388(d-2), hence the
claimed inequality. This includes an initial S occurrence at time zero
and does not require all residual trajectories to terminate. A repeatable
compatible positive-block-growth cycle would create unbounded depth
from fixed n and contradict the inequality.

Run the independent checker with:

```sh
python3 -B scripts/validate_odd_higher_valuation_short_entry.py
```

The frozen complete-pulse baseline has SHA-256
25aca0abeb31ec09960bd6fbce0030bcc8f7b2dc361d99b606bebe0c3c4adba5.
All 2242 direct inherited non-overview bindings and 2229 distinct paths
are checked before and after validation. Only new reviewer files are
written. This is an exact mathematical and computational audit, not a
proof-assistant formalization.
