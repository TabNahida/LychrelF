# From first-pulse extinction to all-width two-critical growth bounds

## 1. The implication and its exact premise

Let b=2m+1>=51 be stationary-positive for the retained-width auxiliary map

    v=c+R_n(c), Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

Leading zeros are retained. Let S be its stationary radial root word of
L pair sums, with two critical sites i1<i2 and v2(b+5)=2. Assume the
complete first-site pulse superset in [the pulse reduction](odd-pulse-memory.md)
becomes empty by relative boundary J-1, where P=L/2 and J=P-2.
Call this premise E. It includes every earlier boundary history.

Under E, every initial retained width n and every defined iterate satisfy

    S-depth>=d>=1 => n>=2L+(2L-3)(d-1).                  (1)

Here S-depth counts full consecutive copies of S at the outside. Thus
the depth is at most max(0,1+floor((n-2L)/(2L-3))). No initial word of
width less than 2L ever acquires S. At width at least 2L, conditional on
ever entering S, first entry takes at most three maps. S cannot be lost
and then recovered. Every compatible cycle of positive S-block growth
returns, including mixed block counts, is excluded.

The [uniform analytic theorem](odd-pulse-adaptive-memory-half-character.md)
already supplies E for every qualifying N=2b+7>=2^28; other frozen
families and finite cases supply it below that cutoff. The separate
finite-cover completion is intended to close the remaining parameters.
The proof of the implication (1) does not use a numerical base cutoff.

The minimum width 2L is attained at time zero by a legal digit splitting
of S. This does not assert a time-three witness at that minimum width,
optimality of the coefficient 2L-3, entry of every trajectory, or
termination of arbitrary Q trajectories. No new ordinary Lychrel
construction follows; Q is different from ordinary reverse-and-add.

## 2. A stronger predecessor exclusion hidden in the pulse theorem

Write Pre for the complete necessary L-pair inverse-prefix relation,
allowing both exterior roots and every terminal carry. The interval
classification writes a possible penultimate word of any complete
two-map chain into S as P_(ell1,ell2), with ell1,ell2 in {0,1,2}.
P_(0,0)=S. The coordinates name the sites in their spatial order,
regardless of which site is critical A.

Premise E proves more than the third normalized reset:

    Pre^2(P_(1,ell2))=empty for ell2=0,1,2.             (2)

To see this, put B=i2-2. Every P_(1,ell2) agrees with the single
first-site length-one word on the processed prefix [0,B). The earliest
possible second-site modification is column B itself. Before i1-2,
the noncritical reset places every two-row inverse path in the same
eight-state incoming superset used by the pulse reduction. Its four
columns lead to the complete phase-two pulse seed. Deleting the inner
row is exact for that seed until B, including all outer carry choices.
E empties the outer superset by i1+(P-3)=B-1. Consequently no such
two-row path reaches B, proving (2) independently of the remaining
output word or terminal carries. Complementing a first critical D site
preserves this argument.

The frozen local window already proves Pre^2(P_(2,ell2))=empty for
every ell2. The [two-row reset](odd-two-critical-reset.md) proves
Pre^2(P_(0,2))=empty. Their critical windows have the required spatial
room in every base in scope. Combining these with (2) leaves only

    P*=P_(0,1)

as a nonstationary interval word with a possible twofold predecessor.
The third reset supplied by E and the all-normalized seven-column
window prove

    Pre^3(P*)=empty.                                  (3)

Equations (2)-(3) concern full predecessor languages, with no requirement
that the preceding words avoid S. This is stronger than a statement
about an avoiding language alone and is needed below.

## 3. Four edges, conditional entry, and no recovery

Consider any complete chain

    W4 -> W3 -> W2 -> W1 -> S.

The last two edges classify W1 as an interval word. If W1 differs from
S and P*, its twofold predecessor is empty by Section 2. If W1=P*,
its threefold predecessor is empty by (3). Therefore W1=S.

Every actual map from a width at least 2L supplies a full necessary
L-pair edge. The last four maps before a purported first entry later
than time three contradict the preceding conclusion. This proves the
conditional entry bound.

If a necessary path leaves S and later returns, prepend stationary
self-edges S->S until the path has at least four edges. Its last four
edges force the penultimate word to be S. Choosing the first return
after departure makes that impossible. Actual widths remain at least
2L after an S occurrence, so actual loss and recovery are excluded too.
This padding argument would be invalid with only avoiding-language
emptiness; the unrestricted predecessor statements are essential.

## 4. The short source and all four possible entry horizons

A source of width 2L-1 has L-1 pairs and a middle digit z. At its
central carry state (a,d,e,f,p), write

    u=2z+a-bd, low=2u+e-bf.

All four digits z,u,low,p are legal. Replace the middle digit by the
synthetic pair sum x=2z and use target carries

    (A,D,E,F,p')=(d,a,f,e,low).

Both first digits of this synthetic raw column are u and both second
digits are low. It is a legal necessary pair edge with output low+p.
Thus the first actual image Y, of width 2L, has a complete necessary
predecessor X*. No finite-center realization of X* is assumed.

If this short source ever enters S, the conditional bound from Y leaves
only entry times 1,2,3,4 measured from the short source.

At times one and two, Y belongs to Pre(S), using the stationary
self-edge if necessary. The universal short-boundary lemma in
[the finite-center theorem](odd-interval-centers.md) excludes every
actual width-(2L-1) predecessor of Pre(S). Its parity proof applies
to every stationary-positive odd base above five: the relevant full
width-2L interval word is even, whereas each actual Q output is odd.

At time four, reflection supplies four complete necessary edges ending
in S. Section 3 forces an earlier S occurrence, contradicting first entry.

At time three the reflected chain is X*->Y->Z->S. Z is a nonstationary
interval word with a twofold predecessor. Section 2 forces Z=P*.
The terminal parity identity of the finite-center theorem holds for
every complete necessary path into an interval word:

    a_L+d_L = m*(ell1+ell2) modulo two.

For P* the right side is odd. However, the actual source Y has exactly
2L digits and no center after those L pairs. Its first addition must
close with a_L=d_L, making the left side even. This contradiction
excludes the third horizon as well.

All four horizons are impossible. A smaller source that eventually
acquired S would have to pass through width 2L-1, because each defined
Q map adds exactly one retained digit. Hence no n<2L ever acquires S.

## 5. Strong induction and compatible growth returns

The exact stationary padding identity says that while an outside S
block persists, its literal residual center evolves by actual Q maps.
Any inner first-addition overflow changes the outside block, so its
persistence ensures the relevant residual maps are defined.

Choose an iterate of depth d>=1 from initial width n. The preceding
section gives n>=2L. Let j<=3 be first entry, allowing j=0. There
is no loss and recovery, so S persists until the selected iterate.
Strip it at first entry. The residual trajectory begins at width

    n'=n+j-2L<=n-(2L-3)<n.

For d>=2 it ends with depth d-1. Strong induction on initial width
gives n'>=2L+(2L-3)(d-2), and hence (1). The d=1 case follows
from the short-width threshold. L>=2 is automatic in the stated class.
This proof includes time zero, empty centers, and every defined time;
it assumes no lifetime bound for arbitrary short centers.

A compatible positive q-block growth return has the exact form
Q^(2Lq)(C)=S^q[C'] with the same retained residual width. A finite
compatible cycle of such returns could be repeated under the padding
identity, accumulating an unbounded number of S blocks from a fixed
initial width. Equation (1) rules that out, including mixed values of q.

## 6. Exact finite controls and limits of shortcuts

The companion certificate checks bases 887, 3327, and 4191. They include
both relative root parities and both possible first critical labels.
For each of the eight nonstationary interval selections it computes
the full necessary predecessor language to depth two, or depth three
for P*. It also computes complete actual preimages for all four
short-source horizons, with every free center digit and inner pair sum
permitted. The certificate saves full canonical language DAGs, not
only sampled paths or layer counts.

The independent checker reconstructs the stationary words with the
pending-digit recurrence, constructs every interval height itself, and
rebuilds each complete language using the frozen sum/difference column
solver and independent center closures. These finite checks exercise
the stronger exclusions and all short-source horizons. Sections 2-5
prove the unbounded implication from E.

The tempting direct transfer of the single-critical proof initially
leaves P_(1,1): its total interval length is even, so terminal parity
alone does not exclude it at the third horizon. Equation (2) removes
this case before parity is used. Discarding it without the stronger
twofold predecessor argument would leave a genuine logical gap.

The first certificate attempt reached Python's recursion limit on a long
root word after completing base 887. Raising the Python and process stack
limits did not remove Python 3.12's separate C-recursion constraint. The
completed runner therefore uses explicit postorder subset construction
and iterative DAG counting and export. It retains the same exact raw
column equations; no interval selection, center alternative, or horizon
is omitted. No inherited implementation is changed.

Reproduction commands and the completed independent mathematical review
are recorded in the continuation's integration audit. The inherited
single-critical proof and all prior pulse documents remain unchanged.
