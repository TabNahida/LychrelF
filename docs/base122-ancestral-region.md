# Deeper ancestry and a smaller base-122 recurrent prefix region

## 1. Result

Let Fhat, L and U-padding rank have the conventions of the frozen
[rank-zero theorem](base122-rank-zero.md). Any hypothetical infinite broad
orbit that starts in L, has rank zero and retained width at least eight
enters the new adaptive prefix region by map 25 and remains there.

The region consists of 16,350 prefix classes of two or three radial pairs.
Its projection onto the first two pairs has 9,260 words. The preceding
404-class region admits 12,949 L-compatible two-pair words; thus the new
necessary eventual condition excludes 3,689 of those words. Counting
adaptive classes against the previous 404 variable-length classes would
be misleading: the new region retains more spatial information, and the
9,260-versus-12,949 comparison uses the same two-pair coordinates.

The complete lists, carry-labelled transitions, ancestry selections,
components and ranks are stored in the certificate. Both branch bounds
inside the new region remain seven narrow maps and ten broad-only maps.
Mixed-branch cycles remain. This is a necessary finite-prefix theorem;
it supplies no actual infinite center or new ordinary Lychrel number.

## 2. Ancestry languages and the delay that matters

For retained width n, M=122^n, and digit reversal R_n, the broad map is

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h), n+1), 0<=h<M.

The narrow branch additionally requires h+R_n(h)>=M. Its label is one;
the complementary defined branch has label zero. Both are included.
The frozen [image-depth theorem](base122-image-depths.md) gives exact
finite-center inverse streams. Write A_d=Fhat^d(L), including A_0=L.
Every actual trajectory starting in L has its time-t state in A_d for
0<=d<=t: remove the last d maps and use forward invariance of L.

An ordinary inverse layer begins in a distinguished untouched state N.
Its first target pair sets its exterior carries and pending digit but
emits no source pair. Every subsequent target pair emits one source
pair. Feeding that output to the next inverse layer therefore introduces
one initial pair delay at each layer. For A_d, the product start is

    (N,...,N,q), d copies of N, q in I_9,
    I_9={(a,b,c,e,9+a-b): a,b,c,e in {0,1}}.

We retain every product state and test whether the frontier after a prefix
is empty. Empty means no finite completion can lie in A_d. Nonempty is
only an exterior necessary condition. In particular the actual middle
flush required for full finite-center membership is not performed here,
and no completeness claim about extendible prefixes is needed.

### Fixed spatial prefixes cannot see unbounded ancestry

A prefix of l radial pairs can activate at most l ordinary inverse
layers. At d=l, its last ordinary layer is initialized at most on the
last symbol, and the bottom I_9 layer is still untouched. At d>l the
extra ordinary layers are also untouched. The active first l layers
have exactly the same possible paths; the untouched suffix is nonempty
and imposes no condition. Consequently, for these exterior frontiers,

    nonempty(prefix, d)=nonempty(prefix, l), d>=l.

This is an all-depth structural saturation result, not extrapolation
from checking d=1,2,3. It does not say A_d itself stabilizes: full finite
centers retain width, delay flushing and central closure. To gain more
from ancestry, one must expose more spatial pairs or retain other
cross-time correlations. The producer applies this proven shortcut;
the independent checker runs each saved depth without it.

## 3. The first unsuccessful filter and the complete two-pair refinement

The previous 738-class adaptive graph has one 404-class recurrent
component. Intersecting every complete saved source/output endpoint with
the A_d prefix condition gives:

| d | Carry-labelled endpoints | Branch-labelled edges | Recurrent classes |
| ---: | ---: | ---: | ---: |
| 0 | 3,510 | 1,247 | 404 |
| 1 | 3,498 | 1,243 | 404 |
| 2,3,4 | 3,498 | 1,243 | 404 |

All processed prefixes have at most four pairs, so the saturation theorem
covers every larger d. Ancestry filtering alone leaves this recurrent
component unchanged. This failed approach is retained in the certificate.

Expand every one-pair class in the 404-class region into all 243 possible
second symbols, rejecting exactly the extensions with empty L frontier.
Keep its existing two-pair classes. This gives 12,949 words. Enumerate
both complete forward carry relations on each word and retain endpoints
whose output is another such word. For state (a,d,e,f,p), input sum s
and inward carry bits A,D,E,F, the independent local equations are

    u=s+a-122A, v=s+D-122d,
    low=u+v+e-122E, high=u+v+F-122f,
    output=242-low-p, next=(A,D,E,F,high).

All four intermediate values must be base-122 digits. The two exterior
roots are (1,1,0,f,9+f), f=0,1. Every actual source/output in the old
region has one of these paths. No arbitrary terminal carry is asserted
to close a finite center.

The complete two-pair graph has 48,680 carry-labelled endpoints and
24,538 branch-labelled edges. It has exactly one cyclic component,
with 9,268 vertices and 17,599 internal branch-labelled edges. Exactly
9,412 vertices can reach it; their maximum entry rank is three.
Filtering at ancestry depths one and two leaves respectively 24,524
and 24,520 edges, but the recurrent component remains exactly the same.
Depth three gives the same result as two, as the delay theorem requires.

Thus every infinite orbit in the previous region enters the 9,268-word
two-pair region within three further maps and remains there. This is
already a strict spatial improvement, despite the failed ancestry filter.

## 4. A bounded selective third-coordinate refinement

To expose ancestry information without constructing all three-pair
classes, count each leading symbol's second symbols inside the 9,268-word
component. Refine the complete classes with at most twenty such symbols.
This deterministic selection chooses precisely the first symbols

    121,126,134,149,164,224,233.

There are 71 selected two-pair words. Replace each by its L-compatible
third-symbol extensions, retaining all other two-pair words. The result
has 17,996 classes. The construction is prefix-free, and it covers every
L word whose first two pairs lie in the 9,268-word region.

For each source class, run its entire word through both forward roots.
Reject outputs whose first two pairs leave that region or whose L
frontier is empty. If the output belongs to a refined two-pair head,
its third pair is needed to identify the target class. Extend the
source by one pair and enumerate all 243 symbols and legal columns.
Exactly 278 carry paths need this extension, and each closes the class
identification immediately. No processed source has more than three
pairs. The original width-eight hypothesis supplies all of these actual
source pairs even at the earliest possible projection time.

The complete graph has 101,792 carry-labelled endpoints and 38,584
branch-labelled edges. Its unique cyclic component has 16,355 classes.
It projects onto 9,260 two-pair words: the following eight former
recurrent two-pair possibilities disappear:

    (126,116), (175,69), (211,117), (223,219),
    (223,223), (223,227), (223,231), (233,225).

Now ancestry does add information. Intersect both endpoint prefixes
with A_1. The retained relation has 101,540 labelled endpoints and
38,536 branch-labelled edges. Its unique cyclic component has 16,350
vertices and 36,924 internal edges. In addition to transient pruning,
these five previously recurrent three-pair classes disappear:

    (121,122,112), (121,130,128), (121,130,129),
    (233,241,136), (233,241,137).

Depths two and three produce exactly the same retained relation. Since
all examined words have at most three pairs, all larger ancestry depths
also give the same exterior selection. These five exclusions illustrate
both the value and the finite spatial limit of the method.

## 5. Why the eventual statement follows

Each of the two new graphs has exactly one cyclic strongly connected
component. Every vertex on an infinite projected path can reach that
component; after entering, the path cannot leave and later return, and
leaving forever would enter an acyclic finite region and terminate.
The certificate supplies all entry ranks by longest paths through the
surviving acyclic exterior. This proves the claimed entry statements,
rather than assuming every graph path is realizable.

The final ancestry-filtered adaptive graph has 17,437 vertices with an
infinite projected continuation and maximum entry rank two. Start the
original rank-zero L orbit at time zero with width at least eight. It
enters the old 404-class region by time 20. Three further maps suffice
to enter the new two-pair component. At that point at least three maps
have elapsed, so membership in A_1,A_2,A_3 is legitimate. The last
adaptive graph then needs at most two further maps. The uniform upper
bound is therefore

    20+3+2=25 maps.

The final two-pair projection is the stated 9,260-word set. Single-branch
subgraphs inside the final component are acyclic, with longest path
lengths ten for branch zero and seven for branch one. Their mixed-branch
union is still recurrent. No smaller branch bound is claimed.

The reduction from an arbitrary hypothetical infinite broad orbit to
an eventual rank-zero L orbit uses only the frozen eventual constant-rank
backward stripping theorem. The value 25 is measured from the selected
rank-zero L start of width at least eight. It is not a uniform bound on
when the original orbit's padding rank stabilizes, and outer padded
branches must not be identified with stripped-center branches.

## 6. Verification, reproduction, and remaining obstruction

The producer uses the frozen forward transition function and inverse
stream implementation. The checker uses a separate Boolean forward
column enumerator and the independent literal-high-digit inverse
columns. It reconstructs every class, labelled endpoint, adaptive
expansion and ancestry selection. Components use iterative Kosaraju in
the producer and iterative Tarjan in the checker. Entry and branch
ranks use separate recursion and sink-pruning implementations. No new
producer arithmetic is imported into the checker.

The focused tests exercise full independent reconstruction, delay
saturation, endpoint and ancestry mutation rejection, graph-component
and branch-rank mutations, and explicit rejection of central-realization
or termination overclaims. Existing literal finite-center proofs are
bound as prerequisites; this package adds no purported closed infinite
center and needs no simulation to justify its necessary graph projection.

```sh
python3 scripts/certify_base122_ancestral_region.py
python3 scripts/validate_base122_ancestral_region.py
python3 -m unittest tests.test_base122_ancestral_region -v
```

The predecessor is `results/entry_checkpoint_verification.json`, SHA-256
`c4ef5fce7d7a50c4eea17a3922cbeb9cc162b4e0a29446c228b8e4ade7b4f979`.
All 3,350 non-overview bindings are preserved. Only this package's new
files are written. The previous certificates and reports are preserved.
The next unresolved issue is compatibility across more spatial
coordinates or actual finite centers within the surviving mixed region;
increasing ancestry depth while keeping these same prefixes cannot
supply another exclusion.
