# Higher odd valuations: local exclusions and a shorter finite source

## Abstract

The completed valuation-two theory suggests two distinct questions at
higher dyadic valuations: which interval predecessor products disappear
uniformly, and which necessary paths survive actual finite-center closure?
This continuation addresses both. At valuation three, complete local
symbolic calculations exclude the double predecessor of a first-site
length-two interval and the triple predecessor of a first-site length-three
interval over an unbounded parameter range. The first-site result permits
either one or two critical sites, with explicit separation from any second
site. Length-one intervals remain the main unresolved local case.

Finite centers behave differently from valuation two. In base 3507,
whose stationary word has 696 radial pairs, a source of width 1391 first
acquires that word after four maps. The exact minimum initial width is
therefore one less than the stationary word's digit width. A complete
five-map inverse language excludes width 1390, while prefix theory rules
out every later alternative entry. This gives the all-width growth bound
n>=1391+1388(d-1), and excludes compatible positive stationary-block
growth cycles in this base.

All maps here are retained-width auxiliary reverse-and-add maps. These
results neither classify arbitrary infinite auxiliary behavior nor give
a new ordinary Lychrel construction. The distinction between necessary
prefix languages and actual finite-center trajectories is essential.

## 1. Dynamics, stationary structure, and interval words

In odd base b, let R_n reverse exactly n digits, retaining leading zeros.
The auxiliary map is

    v=c+R_n(c), Q_b(c,n)=(v+R_n(v)+1,n+1), provided v<b^n.

A defined map increases the retained width by one. Ordinary reverse-and-add
instead uses n+reverse_b(n), canonical digits, and no added one. An ordinary
Lychrel seed never reaches a palindrome under that different map.

Set b=2m+1, N=2b+7=4m+9, and nu=v2(b+5), where v2 is the exponent
of two in an integer. A base is stationary-positive when its auxiliary
root has a stationary return. The frozen classification says this is
equivalent to five being absent from the signed powers of two modulo N.
Let S be the primitive stationary root-return word and L its number of
radial pairs. A radial symbol is the sum of the two opposite digits.
Outside S-depth counts consecutive copies of S from the outside toward
the center.

The stationary reference state is (c,d,1-c,1-d,k), with normalized
pending value r=k+d-c. Its ordinary classes A,B,C,D have first carries
00,01,10,11 respectively. A critical reference site is A(k=m) or
D(k=m); there are at most two sites in the root word.

The [interval theorem](odd-interval-pulses.md) classifies every penultimate
word in a complete necessary two-edge chain W2->W1->S. At each critical
site i choose a length ell in {0,...,nu}. If its sign is sigma=-1 for
A and +1 for D, put

    h_j=sigma*(-1)^(i-j), i-ell+1<=j<=i,
    h_j=0 elsewhere,
    P_j=S_j+m*(h_j+h_(j+1)).

Combine the disjoint intervals at all selected sites. The resulting
family contains exactly (nu+1)^q words when q is the number of sites.
It includes S when every length is zero. This is a complete necessary
prefix classification; a particular temporal chain still needs its own
finite-center closures.

## 2. What valuation two established, and what it did not transfer

The [previous continuation](odd-pulse-completion-research-continuation.md)
proves complete first-site pulse extinction at nu=2 for every
stationary-positive two-critical odd b>=51. Combining that result with
the single-critical theorem and the zero-critical case gives

    n>=2L+(2L-3)(d-1)

at every defined time. No source narrower than 2L acquires S in that
valuation class. The proof uses a stronger predecessor exclusion before
the second critical site and then terminal carry parity at an empty
finite center.

At nu=3 there are four lengths per site. The frozen base-3507 theorem
already proved four-map first entry at width 1393 and a conditional upper
bound of four from width at least 1392. It did not classify shorter
sources. An earlier attempted uniform depth-four length-one obstruction
in one fixed local window also left nonempty affine parameter domains.
Neither finite examples nor that failed short-window proposal justify
transferring the valuation-two theorem unchanged.

## 3. Uniform first-site exclusions at valuation three

The [local-window theorem](odd-valuation-three-local-windows.md) starts
from nu=3, hence m=8t+1. For b>=51, t>=3. In critical-A orientation,
the noncritical prefix resets every inverse stack at the internal
boundary i-3, where the reference is A with

    r=(m-9)/8=t-1.

The reset concerns the first critical site, so it allows q=1 or q=2;
it does not assume that an earlier uncontrolled pulse has disappeared.
The normalized noncritical invariant forces every row unchanged at this
boundary, with first carries 00. Every row except the outermost has
fixed incoming second carry; the remaining bits give a complete incoming
superset of 2^(d+1) depth-d stacks.

The local raw equations retain all carry choices and exact digit legality:

    2x=y-p-a-D-e+b*(A+d+E),
    u=x+a-bA, v=x+D-bd,
    low=u+v+e-bE, p'=u+v+F-bf.

All quantities are affine in the one integer parameter t. Parity guards,
digit inequalities, and intersections of integer parameter intervals are
handled exactly; there is no upper bound on t. Complete symbolic layers
give

    Pre^2(P_first,2)=empty by boundary i+5,
    Pre^3(P_first,3)=empty by boundary i+3.

The terminal mechanisms have elementary numerical gaps. At the final
length-three layer the first row emits at most m+2, while the next row's
pending digit is at least (3m+3)/2. Their gap is (m-1)/2>0. For the
length-two product the corresponding bounds are m+10 and 2m-7, with
gap m-17>0. A legal next row cannot emit less than its pending digit.
The full symbolic reachability establishes these premises for every
incoming stack; the terminal inequalities alone would not do so.

When there are two sites, their modular coordinates are antipodal.
Their separation delta obeys (-2)^delta=-1 modulo N. Here N=13 modulo
32 and N>=109. Values delta<=6 would force N<=65; delta=7 would
force N to divide 127, incompatible with the residue condition. Thus
delta>=8. A second-site interval of maximum length three first changes
column i2-3>=i1+5, after all columns used in the first-site exclusions.
Both exclusions therefore hold for every second-site interval selection.

A complete affine local double-predecessor path for the length-three
interval survives the same short window. This prevents replacing its
triple exclusion by an unsupported double exclusion. The path is a
local survivor from an incoming superset, not a full-root or infinite
trajectory. Length-one products remain outside these exclusions.

### The remaining single-row tail and a narrower sufficient window

The local package also determines the exact length-one seeds. At
relative phase two, the double product has fixed normalized inner row
(0,0,1,2m-1) and outer row (0,0,e,(m-1)/2), e in {0,1}, with every
legal high-bit lift. The old inner-row lifting argument therefore gives
an exact one-row tail on the following interior reference segment.
Its outer first carries differ from the valuation-two seed.

The [memory supplement](odd-valuation-three-memory-window.md) rederives
the lifted annotation 2rho=2r+s+hm with s_2=1,h_2=-3. Since the
inner read alphabet is unchanged, its algebraic update remains

    s'=-s+2epsilon+4z, h'=2K+2beta-h+4z,

and |s_j|<=6j-11 holds through arbitrary legal boundary histories.
The sharper older all-history occupancy estimate is not presumed.

A parity-free sufficient interval is

    (11m+S+8)/16<=r<=(23m-S-12)/32, m>=9S+24,

for an even start in class A or C with incoming |s|<=S, together
with its complement. Four raw columns are impossible. Its three
intermediate normalized differences alpha,beta,gamma all lie strictly
inside the legal range, and the largest fourth difference is at most
-2. The new lower bound forces gamma<=2m-1, removing the exceptional
exchange that invalidates the old larger interval at other congruences.
The proof requires no congruence between m and s modulo four.

Exact coefficient checks cover 208 endpoint margins over an unbounded
parameter domain; 456 selected complete raw windows also agree. The
[separate mathematical review](odd-valuation-three-local-memory-mathematical-review.md)
checks the seed, exact deletion, memory update, and inequalities. The
supplement gives a local sufficient test, not inevitable orbit encounter
or uniform length-one extinction.

## 4. A full-prefix bound in base 3507

For b=3507, m=1753, nu=3, the primitive stationary word has L=696
pairs and one critical A site at phase 681. The frozen independently
verified full-root products give

    Pre^2(P2)=empty, Pre^3(P3)=empty, Pre^4(P1)=empty.

These are unrestricted languages. In any complete five-edge chain
W5->W4->W3->W2->W1->S, the interval classification and the three
exclusions force W1=S. Consequently first entry from width at least
2L takes at most four maps. Prepending stationary self-edges to a first
return after departure also excludes loss and subsequent recovery.

The third exclusion remains a base-specific input here. The uniform
local length-two and length-three results do not supply it for every
valuation-three base.

## 5. Short finite centers change the threshold

Consider a source of width 1391=2L-1. Reflection of its central column
supplies a full necessary predecessor of its first image at width 2L.
The four-map conditional bound then leaves five possible first-entry
horizons from the short source.

The universal short-boundary lemma excludes horizons one and two.
The unrestricted five-edge conclusion excludes horizon five. At horizon
three, the penultimate interval can only be P1 or P3, because P2 has
no double predecessor. Both remaining lengths are odd, so terminal
first-carry parity is odd. Its actual source has exactly 2L digits and
therefore requires equal inward first carries. This excludes the third
horizon. The only possible first entry is at horizon four.

At that fourth horizon, the source of the penultimate P1 word has one
central digit. The empty-center equality of the preceding argument no
longer applies. The [new finite-center certificate](odd-higher-valuation-short-entry.md)
proves this remaining path realizable. It starts with the entire
width-1395 radial language S,x,z, with every x in 0..7012 and z in
0..3506, and performs all five exact finite pullbacks down to width 1390.
The width-1391 language is nonempty; the width-1390 language is empty.

A width-1390 source which ever entered S would first pass through width
1391 and then enter exactly four maps later. It would belong to the
empty five-map predecessor just computed. Still smaller sources must
cross that width. This proves the lower bound for every time, rather
than inferring it from an arbitrary finite iteration cutoff.

The extracted width-1391 source has middle digit 206 and leading digit
1751. Its initial retained width is also its canonical digit length.
All five full digit states are saved, with stationary-prefix flags
[false,false,false,false,true]. This is a new literal minimum-width
fourth-entry witness, two digits shorter than the frozen width-1393
example. Its dynamics remain auxiliary Q dynamics.

## 6. The revised all-width growth theorem

No width below 1391 acquires S, and every possible first entry occurs
at j<=4. Select any later defined iterate of positive S-depth d. S
persists between first entry and that iterate because recovery after
loss is impossible. Exact stationary padding allows stripping S and
following the actual residual center. Its initial width is

    n'=n+j-1392<=n-1388<n.

Strong induction on initial width, including time zero and empty centers,
therefore gives

    n>=1391+1388(d-1).

Any compatible finite cycle of positive stationary-block growth returns
would yield unbounded depth at one fixed initial width. The bound excludes
every such cycle, including mixed block counts. It leaves unrelated
nonstationary infinite behavior open.

## 7. A reusable finite-boundary reduction

The [independent short-entry review](odd-higher-valuation-short-entry-review.md)
also gives a criterion applicable beyond this base. Suppose every complete
(D+1)-edge necessary chain into S has penultimate word S, with D>=1.
Assume the necessary relation represents actual maps at width at least
2L, admits central reflection from width M=2L-1, and has the exact
stationary self-edge and padding identities. Then conditional first entry
from width M takes at most D maps, and loss followed by recovery is
impossible.

Let T_(M+h) be the complete actual width-(M+h) language with prefix S.
The exact language of width-M sources that ever enter is

    E_M = union over h=1,...,D of Pre_actual^h(T_(M+h)).

The union matters. A defined trajectory can terminate after an early
entry, so testing only horizon D need not capture it. Base 3507 permits
that simplification only because horizons one through three are excluded.
For n<M, recursively take the exact actual predecessor E_n of E_(n+1).
If E_B is nonempty and E_(B-1) empty, B is the exact minimum width.
If E_M is empty, B=2L, attained at time zero.

Every first entry then occurs by

    D_star=D+max(0,2L-1-B).

When c=2L-D_star>0, stripping at first entry reduces initial width
by at least c. The same strong induction yields

    S-depth>=d>=1 implies n>=B+c(d-1).

This proposition separates the prefix extinction problem, the finite
center computation, and the positive width decrease. It assumes none
of them automatically at a new valuation. For base 3507, B=1391 and
D=4 give c=1388. For the completed valuation-two class, B=2L and
D=3 give c=2L-3.

## 8. An infinite single-critical arithmetic family

The [arithmetic continuation](odd-higher-valuation-arithmetic-pulse-obstructions.md)
constructs stationary-positive references with exactly one critical A
site for

    N=7^a*17^e*59^c, a,e,c>=1, a+c even.

Their exact stationary period is

    L=696*7^(a-1)*17^(e-1)*59^(c-1).

To see this, put g=-2. The orders of g modulo 7,17,59 are 6,8,29,
with logarithms of 3/5 equal to 4,2,15 respectively. Each order lifts
by the full prime factor at every prime-power step, since its first
lifting coefficient is nonzero. The only shared factor between the
local orders is two, and the two relevant logarithms are even.
Generalized CRT therefore gives g^k=3/5 modulo N. The root coordinate
w0=5/2 reaches 4w=-3 at phase k-1, giving critical A. No critical D
occurs, because -1 is absent from the odd-order subgroup modulo 59.
Finally 5 is absent from the signed powers of two modulo 17, proving
stationary positivity. The parity restriction a+c even ensures b is odd.

The exact valuation-three subclass is

    a odd, c=7-2a-4e modulo eight.

Indeed 7=-5^2, 17=5^4, 59=-5, and 13=5^7 modulo 32, and
nu=3 means N=13 modulo 32. This includes N=7021^k for every
positive k=1 modulo eight, with base 3507 as its first member.
These are infinite arithmetic reference families. The temporal P1
exclusion and fourth-entry witness of the first member have not been
lifted to all of them.

## 9. The failed wider window and a bounded-memory repair

The old F4 extension strip cannot be imported solely from the even-phase
memory congruence. For every integer u>=2, put

    m=16u+1, r=11u+1, s=-1, S=1, h=1.

This lies in that old strip with the correct lift and memory residue.
The arithmetic note supplies four complete raw edges whose normalized
outer values are

    19u+1 -> 18u+2 -> 4u-1 -> -1 -> 24u+4.

The third scalar difference equals 2m+1 and exchanges to -1, so the
old parity argument fails. All digit bounds hold on the unbounded
parameter domain. This is a local counterexample, without a claim of
reachability from the P1 seed. On the new family its reference coordinate
would be nonunit modulo 17, so this particular survivor cannot occur
on the actual root orbit.

More generally, an exceptional exchange in the A/C extension strip at
an even phase relative to critical A forces

    s=7 modulo eight,
    13-4s in -48*<4> modulo N.

The first condition follows from 16r+8c0+s=11m+4; the second
uses the exact A/C coordinate and the even-phase orbit
w=(-3/4)*4^j. Each of the twenty possible memories with |s|<81
is excluded modulo at least one of 7,17,59. Thus the A/C extension
strip is fatal on the entire new family for |s|<=S<=80 and
m>=9S+24, under the stated interior output-alphabet and lift hypotheses.
The new P1 seed/reduction supplies those local hypotheses on its usable
interior segment, but does not ensure a visit while the budget holds.
Neither the other part of the old F4 interval nor its antipodal root
visits are included in this arithmetic repair.

The membership exclusion itself stops sharply: s=-81 gives numerator
337, and -337/48 has base-four logarithms 0,2,22 modulo the three
primes. Their pairwise-coprime lifted orders give membership for every
family member. This does not construct a reachable pulse. In base 3507,
the admitted even-phase visit occurs at relative phase 276, beyond the
first root return at phase 15. The failed universal membership argument
is preserved alongside the useful bounded-memory lemma.

## 10. Evidence and next proof target

The local result is an unbounded affine-parameter argument, with full
symbolic layers and exact terminal gaps. The base-3507 result uses complete
finite languages plus a mathematical reduction from all possible entry
times. The literal source has been independently replayed, and its
existence is distinct from the empty-language proof needed for minimality.
The short-entry reconstruction covers eleven actual pullbacks, 7841
certificate nodes, and 11140 literal digit-addition columns. The local
reconstruction covers 28 complete affine layers and 1276 state/domain
records, with seven deliberate certificate corruptions rejected.

The frozen predecessor is the complete valuation-two checkpoint. Its
proofs, reports, tests, and intermediate failures are preserved. New
verification and source bindings are recorded in the continuation's
[integration audit](odd-higher-valuation-integration-audit.md).

The next structural obstacle is the length-one interval at valuation
three. The new incoming states now have an exact one-row reduction and
a coarse all-history memory bound; what remains is to prove a usable
fatal-window encounter, or a stronger reachable-state obstruction. The
infinite one-critical family gives a structured arithmetic test class.
In the two-critical
case, a first-site exclusion also does not automatically supply a reset
at the second site. Any eventual growth theorem must retain the actual
finite-center obligations illustrated by the width-1391 example.
