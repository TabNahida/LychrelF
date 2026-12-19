# Exact head carries, guarded radial evolution, and short-kernel provenance

## Results and limits

The first radial pair of a defined retained-width Q map has an exact
two-carry formula. Its inward carry is not free: a scan to the first
nonneutral opposite sum determines it, including the literal center
when needed. Away from neutral sums, this gives an exact local update
of k exterior pairs from k+1 genuine input pairs.

These identities give uniform startup results when b=2m+1,
m=1 modulo eight, and m>=9. Put S0=b-3, S1=b+4, the first two
symbols of the stationary radial root when it exists.

* No K3 kernel starts with S0 or acquires it after one Q map.
* At map two, exactly T=(m-5)/4 acquires S0 for m>=17; none does
  for m=9. The attained head disagrees with S at the second pair.
* A K4 kernel has S0 initially or after one map exactly when W=2m-3.
  Both of these states disagree at the second pair.

The head and guarded update laws hold in every odd base under their
stated digit and width conditions. The kernel classifications do not
require an existing stationary root. They do not establish a universal
center-graph exclusion or absence of short stationary prefixes later.

## 1. Exact outermost-pair law

Let x have retained width n>=2 and low-first digits x_0,...,x_(n-1).
For a defined map

    v=x+R_n(x)<b^n, Q(x,n)=(v+R_n(v)+1,n+1),

write c_0=0,...,c_n for the first-addition carries, and d_0=1,...,d_n
for the second-addition carries. The last output digit is d_n. Put

    A=x_0+x_(n-1), epsilon=c_(n-1), eta=d_(n-1).

Definedness forces A+epsilon<b. Thus A<=b-1 and c_1=0. The outside
first-sum digits are A and A+epsilon. For b=2m+1, set

    delta=d_1=floor((2A+epsilon+1)/b)=[A>=m],
    F=d_n=floor((2A+epsilon+eta)/b).

The new outside radial sum is B=2A+epsilon+1-b*delta+F. The carries
delta and F differ exactly when 2A+epsilon=b-1 and eta=0. Since b-1
is even, this means A=m and epsilon=eta=0. Consequently

    B=2A+epsilon+1-2m*[A>=m]-chi,
    chi=[A=m and epsilon=eta=0].                     (1)

The exceptional subtraction is real: actual finite words can have
chi=1 and hence B=0. The small complete controls contain 108 examples.

For m>=9, solving B=S0=2m-2 in (1) gives precisely

    A=m-2, epsilon=1, or A=2m-2, epsilon=1.           (2)

The output outside digits are respectively [b-3,0] for new acquisition,
and [b-4,1] for persistence, listing the low digit first. The exceptional
case A=m produces only B=0,1,2. Thus head entry needs the provenance
of epsilon; an algebraic preimage in (2) is not sufficient.

## 2. Exact inward carry from a neutral-run scan

A reverse-sum column with opposite sum a sends an incoming carry c to
floor((a+c)/b). On c in {0,1}, this is constant zero for a<=b-2, the
identity for a=b-1, and constant one for a>=b. Call a=b-1 neutral.

For any inner retained word, inspect its opposite sums from outside
inward, including twice its middle digit for odd width. The first
nonneutral sum determines its outgoing high carry: zero below b-1,
one above b-1. If all sums are neutral, the outgoing carry equals its
incoming low carry. Indeed, in the usual low-to-high addition, the
last nonidentity update occurs at the high-side copy of that outermost
nonneutral pair. Every later update is an identity. An empty inner
word also preserves its incoming carry.

The first-addition inner word has incoming carry c_1=0. Therefore
epsilon=1 exactly when its first nonneutral opposite sum exceeds b-1;
it is zero if that sum is smaller or if all inner sums are neutral.
For eta, apply the same scan to the inner digits of v, with incoming
carry d_1. An entirely neutral run then returns d_1, not necessarily zero.

A truncated exterior ending in a neutral run needs additional inner
information. Allowing both carries gives a containing language that
need not preserve actual short-kernel provenance.

## 3. A guarded local radial map

Let n>=2k+2, and let A_0,...,A_k be the first k+1 genuine, disjoint
source pairs. Assume

    0<=A_j<=2b-2, A_0<=b-2,
    A_j!=b-1 for every 0<=j<=k.                       (3)

The bound on A_0 guarantees that the first sum fits for every inner
completion: its high outside column is at most A_0+1<=b-1. Put
h_j=[A_j>=b]. Nonneutrality fixes both outgoing first carries of pair
j to h_j. Hence the needed first-sum opposite sums are

    U_0=2A_0+h_1,
    U_j=2A_j-2b*h_j+h_(j-1)+h_(j+1), 1<=j<k.        (4)

For j>=1 the first digits receive incoming carries h_(j-1),h_(j+1)
and both outgoing carries are h_j, proving (4) by the column equations.
Require also U_j!=b-1 for every 0<=j<k, and define

    F(u)=u-(b-1)*[u>=b].

The exact first k output pairs are

    B_0=F(U_0)+1,
    B_j=F(U_j)+F(U_(j-1)), 1<=j<k.                   (5)

Because the new width is n+1, output pair j>=1 combines the low second
digit of old pair j with the high second digit of old pair j-1. The
nonneutral U values fix the needed second carries. Summing those two
column equations gives

    U_j+U_(j-1)-(b-1)([U_j>=b]+[U_(j-1)>=b]),

which is (5). At j=0, the incoming increment supplies the extra one.
No deeper radial symbol or finite-center carry remains.

These are sufficient guards, not necessary conditions for Q to exist.
A_0>=b certifies an undefined first sum. By contrast A_0=b-1, or a
failed neutral guard, means that this particular local certificate is
unavailable; it does not certify undefinedness. The scan in Section 2
can resolve additional cases. Output B_0 may be at least b and cause
the next Q map to fail, without invalidating the current map.

The [guarded radial implementation](../lychrelf/guarded_radial_dynamics.py)
and its focused tests implement this rule separately from the kernel
checker below. The width bound n>=2k+2 is substantive: k+1 pairs
cannot be supplied by treating a short literal center as free digits.

## 4. Complete first and second head classification for K3

Let K3(T)=2T(b+1)+1 have retained width three, with odd
1<=T<=2m-1 and m=8t+1, t>=1. Put s=T modulo m, 0<=s<=m-1.
Each s has exactly one allowed odd label T. The kernel digits are
[2s+1,2s,0] for odd s, and [2s,2s,1] for even s. Its head is always
A=2s+1 and its middle digit is 2s. Since A<=b-2, the first Q map
is defined for every kernel.

The inward first carry equals [4s>=b]. Substitution in (1) gives the
complete first-image head:

    B=4s+3          for 0<=s<=(m-3)/2,
    B=1            for s=(m-1)/2,
    B=4s+4-2m      for (m+1)/2<=s<=m-1.              (6)

At A=m, the first-sum digits are [m,2m-2,m]. Their middle opposite
sum 4m-4>=b forces eta=1, so chi=0 and the isolated value B=1 is
correct. The initial head is odd and cannot equal even S0. In (6),
the first branch is odd, the middle value is one, and the last branch
would equal S0 only at nonintegral s=m-3/2. This proves the first-map
exclusion.

At map two, (2) and the preceding exclusion leave only B=m-2 with
the next inward carry one. Equation (6) forces the unique allowed label

    s=T=(m-5)/4.

Its first image is exactly

    [m-2,2m-10,m-3,0].                               (7)

Its inner opposite sum 3m-13 generates carry one exactly when
3m-13>=b, or m>=14. In the stipulated congruence class, this is
m>=17. For those m, the second full image is

    [b-3,b-28,b-28,b-4,0].                            (8)

Its second radial sum is 2b-32. Equality with S1=b+4 would require
b=36. Thus map two has the asserted unique head acquisition, and
that head never extends to two stationary pairs. For m=9 there is
no acquisition at map two.

There is also a uniform free-carry false positive. The kernel with
T=(m-3)/2 has source [m-2,m-3,0]. Assigning epsilon=1 would give
S0 in one map by (2), but its actual middle sum 2m-6<b forces
epsilon=0. Its actual next head is b-4. This identifies the discarded
center obligation exactly.

## 5. Initial and first-image heads of K4

Use the width-four family

    K4(W)=2W(b+1)^2+(2-delta)b^2+3+delta,
    W odd, 1<=W<=2m-3, delta=[W>m].

Its digits can be calculated by applying Q to [W,W,1]. The first-sum
digits are [W+1,2W-b*delta,W+1+delta]. The low and final second
carries both equal [W>=m]. Therefore the initial outside sum is

    A=2W+3          if W<m,
    A=3             if W=m,
    A=2W+4-2m       if W>m.                           (9)

All these values are at most b-2, so every first Q map is defined.
Equation (9) equals S0 exactly at W=2m-3. The fresh-acquisition head
m-2 from (2) never occurs: the first branch would require the even
W=(m-5)/2; the middle branch would require m=5; and the last branch
is even whereas m-2 is odd.

At the endpoint the exact kernel digits are

    K4(2m-3)=[b-4,b-15,b-4,1].                       (10)

Their inner sum 2b-19>=b forces epsilon=1, so their first image
retains S0. The second radial sum of (10) is 2b-19. In its first
image, the second radial sum is

    3b-41       for b=19,35,
    2b-40       for b>=51 in the class b=3 modulo16.   (11)

Indeed, the first-sum outer and inner opposite sums are U0=2b-5
and U1=2b-37. The inner second carry is zero at b=19,35 and one
at b>=51. Summing the two relevant output columns gives (11).
None of 2b-19, 3b-41, or 2b-40 equals b+4 at an allowed b.
This proves both the unique K4 head persistence and its second-pair
disagreement.

## 6. Verification and remaining obligation

Run:

```sh
python3 -B scripts/verify_odd_kernel_head_provenance.py
```

The [report](../results/odd_kernel_head_provenance.json) records 11148
complete small retained words, including 5654 defined maps, checked
by literal carry arrays against whole-integer reversal. These controls
include the exceptional subtraction, both neutral-run scans, leading
zeros, and empty inner words.

Complete kernel controls cover m=9,17,...,1025: 66176 K3 kernels and
66048 K4 kernels. Six larger parameters, up to m=8*10^30+1, verify
the attained families and the free-carry false positive by complete
integer arithmetic. These finite checks support the implementation;
Sections 1-5 prove the unbounded statements.

The guarded local rule identifies when deeper carry data can be omitted.
It does not say that a sequence of locally admissible exterior steps
can all be filled by one evolving finite center. Likewise, two startup
maps do not decide the graph horizon 2L or prohibit later prefix entry.
A universal exterior obstruction must still preserve actual provenance
through unresolved neutral runs, or use another invariant.

No historical inverse product or inherited test suite is replayed here.
These auxiliary results are not an ordinary Lychrel construction or a
proof of general Q termination.
