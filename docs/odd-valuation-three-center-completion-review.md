# Separate review of the exceptional finite-center completion

## 1. Verdict and review roles

The [fixed-base completion](odd-valuation-three-exceptional-growth-completion.md)
and [paper continuation](odd-valuation-three-center-completion-research-continuation.md)
pass this separate mathematical composition review. In base 224691,
with L=74154, their conclusions are supported:

* The exact minimum initial retained width for eventual outside S
  occurrence is B=148308=2L.
* Conditional on entry, the first occurrence is at time at most five.
  An actual source of width 148308 attains time five.
* Loss followed by recovery is impossible, and every iterate of outside
  depth at least d>=1 from initial width n satisfies

      n >= 148308 + 148303(d-1).

* Compatible positive stationary-block growth cycles are impossible
  at every finite retained width in this base.

The reviewer did not author either synthesis document or the component
center and existence packages. Their existing separate researcher
reviews remain dependencies. This review newly audits the composition,
recomputes the decisive center conditions over the saved complete
terminal layers, and checks the selected actual witness's local centers
and last-column modification. It does not rerun historical products or
repeat the six-word full literal reconstruction already supplied by the
[actual-witness review](odd-valuation-three-actual-fifth-entry-review.md).

No blocking finding was identified. The minimum width and entry-time
bound are sharp; attainment of the depth inequality at every d is not
proved. Neither arbitrary auxiliary termination nor an ordinary
reverse-and-add embedding follows. No new ordinary Lychrel construction
follows from this continuation.

## 2. Temporal conclusion and the complete short-horizon union

The frozen complete relation contains both exterior roots and all
terminal carries. Its exclusions Pre^2(P2), Pre^3(P3), and Pre^5(P1),
together with the complete interval classification, imply that every
six-edge chain ending in S already has penultimate prefix S. Taking
sufficient final incoming rows for each nonstationary interval uses
complete predecessor emptiness, not an avoiding-only assertion.

An actual first entry from width at least 2L later than time five would
supply six final necessary edges with nonstationary penultimate prefix.
For a recovery segment starting at S, prepend necessary stationary
self-edges until there are at least six edges. Its first recovery still
has nonstationary penultimate prefix. These extra necessary edges need
not close actual centers. This proves no recovery for an actual orbit
after its first S occurrence, since all of its widths are then at least
2L. There is no application below the necessary-edge width threshold.

At M=2L-1 the first actual image has width 2L. Conditional temporal
boundedness leaves initial times one through six. The reflected central
digit supplies the additional necessary first edge, eliminating first
entry at six. The frozen short-boundary lemmas remove one and two.
At three, P2 has a forbidden double predecessor, while P1 and P3 have
odd terminal first-carry parity and cannot have the required empty
source center at width 2L. At four or five, the incoming row counts
exclude P2 and P3, leaving P1.

Thus the entire width-M ever-entry language is the union of the
fourth- and fifth-horizon languages. A proof for only the final horizon
would not suffice: an earlier occurrence need not continue to the
chosen later horizon. Both reviewed packages have the same source
width 148307, and together eliminate this exact union.

## 3. Independent local re-evaluation of both exclusions

The companion reads the frozen complete terminal layers, without
importing any component numerical implementation. For a retained
center C of width k, a raw row (a,d,e,f,p) closes exactly when

    first = C + R_k(C) + a = U + d*b^k,
    second = U + R_k(U) + e = V + f*b^k,

with 0<=U,V<b^k. The output center is the k digits of V followed
by pending digit p. This whole-center calculation retains zero digits
and treats k=0 literally: its two requirements become a=d and e=f.

Among all 320 fourth-horizon terminals, exactly 96 close the middle
empty center. Every survivor has inner and middle rows

    (1,0,1,f,f), (0,0,h,h,168506).

The inner first sum equals 337013=224691+112322. Its actual carry one
contradicts the required zero. The companion checks every survivor,
not only the representative forms or their reported counts. Complete
product reconstruction remains attributed to the bound fourth-entry
review, which rebuilt all 2688 stacks and 928 last edges.

Among all 448 fifth-horizon terminals, successive inner gates retain
64, then 16, then zero stacks. The last survivors have centers

    [] -> [56063] -> [224252,168506]

and next first carries (1,0). Their two-digit opposite sum is 392758;
both first columns carry one. The independently computed outgoing
carry is therefore one, again contradicting zero. This occurs before
outer reflection and the final P1-to-S center, so it excludes the
containing set without assuming every terminal is root reachable.
The existing fifth-horizon review supplies complete last-edge coverage.

The same center arithmetic verifies all five local maps of the actual
width-2L witness using its modified terminal stack, in time order.
It reproduces every center and accepts the final P1-to-S row. Changing
the old high second carries back to zero rejects the one-digit and
three-digit centers. The source recipe's 25 radial modifications are
compared with the saved full-root witness inputs, and the changed final
raw column is checked directly. The separate full literal review,
including all 296620 raw boundary states and 1483100 addition columns,
is required for global actual existence; local closure alone is not
substituted for it here.

## 4. Minimum width, time zero, and induction on arbitrary width

Every defined map increases retained width by exactly one. A source
of width less than M would have to cross M before acquiring the
2L-digit exterior S block. The empty ever-entry language at M excludes
all such sources. A legal split of S around an empty center has width
2L and contains S already at time zero. This establishes the exact
minimum without assuming indefinite persistence of that source.
The independent actual five-map witness separately establishes sharp
positive-time entry at the same minimum width.

For d>=2, select an actual event of depth at least d and let j be its
orbit's first S occurrence. The preceding minimum result gives initial
width n>=2L, hence 0<=j<=5. Stripping that occurrence leaves width

    n' = n+j-2L <= n-(2L-5) < n.

The padding identity applies on the inner Q domain. Its exact
out-of-domain branch changes the last outside pair by one, destroying
S immediately. If that happened before the selected event, S could
never return; if it happened on the event's map, the event would not
have S. Thus every required residual map is defined. If the chosen
depth is already present at first entry, the residual event is time
zero and no maps need to be stripped.

Set c=148303 and B=148308. Strong induction on nonnegative initial
retained width, with the depth-one assertion supplied by the minimum,
gives n'>=B+c(d-2). Consequently

    n >= B+c(d-2)+2L-j
      = B+c(d-1)+(5-j)
      >= B+c(d-1).

This symbolic identity is checked with d left as an indeterminate in
the companion. It is not a finite-depth extrapolation. A residual
starting at width zero causes no loophole: if it eventually had positive
depth, the previously proved minimum applies to that residual too.
The proof also handles any number of initial S blocks through j=0.

For fixed finite n, the resulting finite depth bound contradicts any
repeatable compatible return adding a positive number of S blocks.
Exact padding lifts such a return through every previously added block.
A cycle with varying positive edge block counts has the same
contradiction after composing its finitely many edges. This excludes
unbounded stationary growth, not an infinite orbit with bounded or
zero stationary depth.

## 5. Paper consistency, general graph scope, and reproducibility

The paper's general D5 mixed-width graph is kept separate from the
fixed-base proof. Its stated local family has m-1 four-digit vertices,
joined to m three-digit vertices; both retained width and center value
belong to vertex identity. The duration 2L+e-d telescopes to 2L times
the number of cycle edges. The paper preserves the hypotheses m odd,
m>=3 and L>=3, the m=1 exception, first-entry ordering, and the
separation of local closure from root reachability. The general graph
proof and arithmetic are supplied by their separate component companion;
this review checks the summary against that source, without re-certifying
the entire symbolic family. None of
those conditional graph assertions is needed to prove the stronger
fixed-base inequality above. Since every width below 2L fails to enter
in base 224691, all 224689 of its local graph vertices have no entry
edge without a large graph search.

The [same-author composition audit](../scripts/verify_odd_valuation_three_exceptional_growth_completion.py)
correctly labels its role as checking saved premises and arithmetic,
with the unbounded proof in the mathematical note. Its mutation checks
are interface controls, not independent proofs of those premises.
The present review supplies the separate synthesis assessment.

Run the [review companion](../scripts/review_odd_valuation_three_center_completion.py)
with:

```sh
python3 -B scripts/review_odd_valuation_three_center_completion.py
```

The [report](../results/odd_valuation_three_center_completion_review.json)
binds the exact reviewed documents, all component evidence, and this
review. It records the independently computed center counts, local
witness checks, symbolic induction identity, scope controls, and source
hash verification. The frozen five-row checkpoint has SHA256
cbfc38365ecbd013808d9470ad72f22e3c5bbc82a87359100f2aafbd12952439.
Its 2346 direct non-overview bindings and 2331 distinct paths are
preserved before and after the review. Only the new review files are
written. No historical tests or old full symbolic products are rerun;
this is not proof-assistant formalization.
