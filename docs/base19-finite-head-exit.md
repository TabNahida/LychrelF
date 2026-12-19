# A uniform finite exit bound for an actual base-nineteen head

Use retained-width base-nineteen Q:

    V=X+R_n(X),   Q(X,n)=(V+R_n(V)+1,n+1),   V<19^n.

Write S=(16,23,9) for the stationary three-pair radial prefix. Every
pair in this note is a genuine disjoint pair. A word too short to have
three pairs does not begin S.

**Finite head-exit theorem.** Suppose Y is an actual Q image, its outside
pair is 16, and it does not begin S. Its head changes to 15 within at
most 33 further Q maps. Those maps are defined through the first head
change. More precisely, if Y has retained width n, the bound is

    27+max(0,10-n).

An actual image with head 16 necessarily has n>=4. In particular the
bound is 27 when n>=10. The constants are not claimed optimal. This is
a head-exit statement, not termination of the Q trajectory.

There is also a consequence for hypothetical infinite orbits. After
an actual visit to summary Z=000000 at time at least two, consecutive
Z visits are separated by at most 38 maps. Once the widths are at least
ten, the bound is 32. These are necessary restrictions on an infinite
orbit, not a construction of one or a universal termination result.

## 1. A missing stationary prefix cannot appear in a later image

The all-width inverse facts in
[the base-nineteen growth theorem](auxiliary-growth-returns.md) say:

1. An output beginning S has a source beginning a triple in
   T={7,16} x {23,32} x {0,9}.
2. An actual Q image beginning a triple in T must begin S itself.

The width-five center closure is part of those facts: a width-five
source cannot produce S. Therefore, if an actual image Y lacks S,
its next image cannot begin S. Otherwise Y would begin T and, because
it is already an image, would begin S. Iteration proves that every
later defined image also lacks S. This argument covers short initial
widths; it does not assume that Y already has three pairs.

The actual-image premise matters. The assertion is not made for every
arbitrary initial word lacking S.

## 2. Four finite graphs with a bounded amount of future information

Start with all possible second pairs, without an image or asymptotic
second-pair filter:

    V_2={(16,x):0<=x<=36}.

For a set V_p of p-pair words, form the graph G_p of all possible
one-map prefix transitions whose source and target both belong to V_p.
Delete vertices without a successor, simultaneously in rounds, until
the survivor set K_p stops changing. For p>=2 put

    V_(p+1)={A followed by z : A in K_p, 0<=z<=36,
                              the first three pairs are not S}.

The relation is computed directly from both additions' digit equations.
At a cut let (a,d,e,f,h) denote the low/high first carries, low/high
second carries, and pending high output digit. The outer roots are
(0,0,1,f,f), f=0 or 1. At source pair x enumerate D,F in {0,1}:

    A,u=divmod(x+a,19),
    v=x+D-19*d,           require 0<=v<19,
    E,l=divmod(u+v+e,19),
    h'=u+v+F-19*f,        require 0<=h'<19.

The output pair is l+h, and the next state is (A,D,E,F,h'). Every
terminal state accepts. Thus every actual prefix transition is included,
irrespective of its finite center. The
[finite-tail closure lemma](critical-prefix-entry-languages.md) also
shows that each individual edge can be completed: constant summaries
000000, 011011, 100100, 111111 supply all four outgoing carry pairs.
No assertion about compatibility of an arbitrary temporal graph path
is needed.

The complete finite certificate is:

| Radius p | Vertices in V_p | Edges in G_p | Vertices in K_p | Strict deletion rounds d_p |
|---:|---:|---:|---:|---:|
| 2 | 37 | 39 | 10 | 5 |
| 3 | 369 | 535 | 78 | 7 |
| 4 | 2886 | 4068 | 82 | 8 |
| 5 | 3034 | 3114 | 0 | 7 |

The [report](../results/base19_finite_head_exit.json) stores all vertices,
indexed edges, survivors, and simultaneous deletion layers. The verifier
constructs the graphs from raw columns without importing the summary
API. Its deletion implementation propagates outdegrees backwards; it
also checks the exact deletion-rank recurrence.

Here is the time accounting. If a graph stabilizes after d deletion
rounds, a vertex removed in round j cannot start a path of j edges
in that graph (number rounds from one). Hence every vertex followed
by at least d edges of a path belongs to the survivor set.

Suppose an actual trajectory of initial width at least ten has head 16
and lacks S at all times 0,...,L. It traces L edges in G_2. Its prefixes
through time L-5 therefore belong to K_2. Their one-pair extensions trace
a path in G_3. Prefixes through time L-12 belong to K_3, and those
through time L-20 belong to K_4. Consequently, if L>=27, its initial
five-pair prefix would have seven following edges in G_5 and would
belong to K_5. That set is empty. Thus

    L<=26.                                                  (1)

This is a finite-duration conclusion; it does not assume infinite
survival or membership in a survivor set without enough future maps.
The width guard supplies five genuine pairs throughout the argument.

## 3. Converting the path bound to a head-exit bound

The [exact head law](odd-kernel-head-provenance.md), specialized to
head 16 in base 19, is

    A_next=15+epsilon,    epsilon in {0,1}.

Q is always defined at head 16: the outside column of its first
addition is at most 17. Thus while head 16 persists, each further
map exists, and the first different head is exactly 15.

For an actual image without S, Section 1 prevents S at all later
times. If its initial width is at least ten and the head did not change
by map 27, it would give 27 edges forbidden by (1). Hence the exit
occurs by map 27.

For a smaller width n, either the head exits before width ten, or
10-n defined maps bring it to width ten. Applying the preceding bound
there proves 27+max(0,10-n).

Finally an actual image with head 16 cannot have width two or three.
A defined one-digit source c has 0<=c<=9 and output value 4c+1 at
width two. Its outside digit sum is odd. A defined width-two source
has radial sum 0<=A<=18 and output value 40A+1 at width three. Its
outside sum is

    2A+1,       if A<=8;
    2A-17,      if A>=9,

again odd. Widths zero and one do not have a genuine outside pair.
Thus n>=4, giving the all-width bound 27+6=33.

## 4. Bounded gaps between low-summary visits on an infinite orbit

Use the inherited [summary dwell and head-trap theorem](odd-summary-dwell-and-head-trap.md).
After time two, an infinite base-nineteen Q orbit can use only

    Z=000000,   R=000011,   H=011011,

and every surviving R is followed by Z. Any infinite-orbit H state
has head at most 16. Head 17 is excluded by the actual-image trap;
head 18 either has no next map or leads to head 19 and then failure.
H requires head at least nine.

For an H run starting at A<=15, the inherited dwell inequality is

    2^(r-1)*(16-A)<=7,

where r is the number of consecutive H states. Therefore r<=3.
After at most three maps it leaves H, and at most one additional
R-to-Z map is needed. While H persists, a head below 16 cannot rise
back to 16; this also follows from D_next=2D-epsilon for D=17-A>=2.

Once an actual Z is visited, S is absent and Section 1 keeps it absent
forever. Starting from a later H with head 16, Section 3 reaches head
15 within 33 maps, or 27 maps if the width is at least ten. The next
Z therefore occurs within at most 37 or 31 maps, respectively. These
bounds include the lower-head H run and the possible R-to-Z step.

Starting at Z, its next state is Z, R, or H. Counting that first map
gives the safe bounds

    next Z visit within 38 maps;
    next Z visit within 32 maps once width is at least ten.   (2)

The time-at-least-two condition places the orbit in the inherited
actual-image summary relation and supplies a genuine outside pair,
even for a width-zero initial seed. No optimality is claimed for (2).
For the residual center in the infinite-orbit normal form, these bounds
apply after its first such Z visit. They leave infinitely many bounded
returns possible and do not prove termination.

## 5. Reproduction and limits

Run `python3 -B scripts/verify_base19_finite_head_exit.py`.
Besides rebuilding the four complete graphs, it checks the small-width
formulas and all 361 relevant radial source profiles of width three.
Exactly 18 yield actual width-four images with head 16; their observed
head exits are at most seven maps. It also independently replays the
first images of the four saved cycle witnesses. Those actual-image
head runs exit after 11, 14, 13, and 12 maps, respectively.

These finite controls are separate from the all-width proof. The report
binds the script, this note, inherited proof dependencies, and saved
witness data by SHA-256. It does not claim the upper bounds are sharp,
that arbitrary graph paths are actual trajectories, or that leaving
head 16 terminates Q. All statements are specific to the retained-width
base-nineteen auxiliary dynamics; no ordinary Lychrel assertion follows.
