# A second-pair restriction on a persistent head

Let `b=2m+1>=19` be odd. Use retained-width Q, including leading
zeroes, and genuine radial pairs. This note sharpens the eventual-head
alternative in [the dwell theorem](odd-summary-dwell-and-head-trap.md).
It does not prove that the second pair becomes stationary.

**Necessary-tail theorem.** Suppose an actual infinite Q orbit eventually
has first radial sum `b-3` at every step. Then, sufficiently far along
that tail, its second radial sum X always belongs to

    [b+4,(3b-3)/2] union [(3b+7)/2,2b-6].             (1)

These are integer intervals. In base 19 they are `[23,27]` and `{32}`.
The value `b+4` is the second stationary symbol when the stationary
root exists. The theorem allows other values and does not assert that
an infinite finite-seed Q orbit exists.

The new image-provenance ingredient excludes the competing constant
second sum `b+3`. More quantitatively, let `Y=Q(Z)` have width at least
six and suppose both Z and Y have head `b-3`. If Y has second sum
`X<=b+3`, its head changes within at most seven further Q maps. For
`b>=25`, six maps suffice. These bounds concern loss of the specified
head, not termination of Q, and optimality is not asserted.

## 1. Exact second-pair drift

Consider a source of width n>=4 with head `A0=b-3`. Let epsilon be
the first carry from its interior into the high outside column. The
[head law](odd-kernel-head-provenance.md) gives

    A0'=b-4+epsilon.                                  (2)

Thus head persistence is equivalent to epsilon=1. Let X be the genuine
second pair. The neutral-run carry rule implies `X>=b-1`. If `X=b-1`,
the low first carry leaving this pair is zero, its inner high carry
must be one, and its first-sum opposite sum is exactly `b-1`.

For `X>=b`, both first carries leaving the second pair are one. Write
r for its inward first carry, which is the actual center carry with
incoming low first carry one. Its first-sum opposite sum is

    U=2X-2b+r,  r in {0,1}.                           (3)

The outside first-sum opposite sum is `2b-5`, so the second low carry
entering pair one is one. Write delta and eta for the outgoing low
and high second carries at that pair. The new second radial pair is

    X'=U+b-4-b*delta+eta.                             (4)

If `U!=b-1`, both outgoing second carries equal `[U>=b]`, giving

    X'=2X-b-4+r-(b-1)*[U>=b].                         (5)

If `U=b-1`, then delta=1 and `X'=b-5+eta` is either `b-5` or `b-4`.
This also covers the first-neutral case `X=b-1`. No independent high
carry is substituted for the actual finite center in these formulas.

Equations (3)-(5) imply `X'<=2b-6` on every persistent-head map.
Indeed, below the neutral second sum, U is at most b-2. Above it,
U is at most 2b-3 because X<=2b-2. Both cases give that same bound;
the neutral case is smaller.

If X<=b-2, the head changes on the next map. At X=b-1 it changes
within two maps. For `b<=X<=b+2`, U<=5<b-1, so (5) gives

    X'=2X-b-4+r<=X-1.                                (6)

Consequently X=b, b+1, b+2 force a head change within respectively
two, three, four maps. In particular an infinite persistent-head tail
cannot contain X<=b+2. The remaining lower boundary is X=b+3.

## 2. Image adjacency excludes the constant value b+3

Assume `Y=Q(Z)` and both heads are b-3. Its low and high outside
digits are fixed by the persistent-head map:

    y_0=b-4,  y_(n-1)=1.                             (7)

Y belongs to the larger image language `V+R_(n-1)(V)+1`. Let k_i
be its addition carries, with k_0=1 and k_(n-1)=1. The inherited
[image adjacency identity](odd-summary-image-provenance.md) gives

    k_1=1,  y_(n-2)=b-5+h,  h=k_(n-2) in {0,1}.      (8)

Now suppose its second sum is b+3. Equation (8) forces `y_1=8-h`.
This is strictly between zero and b-1. Applying the same carry
identity at index one therefore forces `k_2=h` and

    y_(n-3)=y_1-1+g=7-h+g,  g=k_(n-3) in {0,1}.      (9)

For completeness, a mismatch between k_2 and h would change the two
digits' difference by b, which is incompatible with the strictly
interior digit y_1. Thus (9) does not assume a nonneutral source pair.
For the genuine third pair C, the width guard n>=6 now gives

    C<=b+7.                                         (10)

At X=b+3, equation (3) gives U=6+r<b-1, and (5) becomes
`X'=b+2+r`. To retain X=b+3 for another step one must have r=1.
This forces C>=b-1. The low first carry entering C is already one,
and its high outgoing carry is r=1. Writing s for the actual inward
first carry after C, its first-sum opposite sum is

    V=2C-2b+1+s<=16<b-1.                             (11)

The formula includes C=b-1: in that neutral case the high carry
condition forces s=1. Because U=7 and V<b-1, both outgoing second
carries at each of these two pairs are zero. The new third pair is
therefore exactly

    C'=V+7=2C-2b+8+s<=23.                            (12)

If b>=25, this is below b-1, so the next inward carry r is zero.
The second sum must drop to b+2 on the following map. If b is 19,
21 or 23, one more step retaining X=b+3 would give

    C''<=2*23-2b+9=55-2b<b-1.                        (13)

Thus X=b+3 can occur for at most three consecutive states beginning
at Y; for b>=25, at most two. It then drops to b+2 unless the head
has already changed. Adding the four-map bound from Section 1 proves
the stated seven- and six-map head-exit bounds. The actual-image
premise supplies (8)-(10); this is not a result for arbitrary words
with the same first two radial sums.

## 3. The four-value middle gap

Every sufficiently late state of an infinite persistent-head tail is
an image of a preceding state with the same head, and its width is at
least six. Sections 1-2 therefore force X>=b+4, while (4) gives
X<=2b-6. Its successor must also be at least b+4.

If U<b-1, integrality in (3) implies `X<=(3b-3)/2`. If U=b-1,
the successor is below b-1 and is impossible on this tail. If U>=b,
equation (5) and X'>=b+4 imply

    2X+r>=3b+7, hence X>=(3b+7)/2.                  (14)

The final rounding uses odd b and r<=1. This proves (1): the four
integers `(3b-1)/2,...,(3b+5)/2` cannot occur. In the containing scalar
relation, the displacement D=X-(b+4) obeys

    D'=2D+r-(b-1)*[U>=b].                            (15)

The bit r still comes from the evolving interior. Equation (15) is
not a closed scalar dynamics.

For the bases b=16t+3, t>=1, the earlier infinite-orbit dichotomy can
therefore be sharpened: an infinite finite-seed Q orbit either visits
summary 000000 infinitely often, or eventually has summary 011011,
head b-3 and second sum in (1). No alternative is eliminated here.

## 4. A genuine finite repeated-cycle control

In base 19 start from the low-first retained word

    [16,18,0,13,0,6,0].

Beginning at its first Q image, the head stays 16 for twelve states.
The first eight second sums are

    25,27,32,24,25,27,32,24.                          (16)

These are two consecutive traversals of the same nonconstant four-cycle
in the scalar containing relation, on one actual finite trajectory.
The following second sums are 26,30,20,17, and the next head is 15.
All twelve second sums differ from the stationary second symbol 23.
Thus a substantial finite stretch of persistent head does not itself
force the second pair to be stationary. This witness asserts neither
arbitrarily many cycle traversals nor an infinite compatible orbit.

## 5. Verification

Run `python3 -B scripts/verify_odd_persistent_head_second_pair.py`.
Its [report](../results/odd_persistent_head_second_pair.json) records
complete bounded radial-profile controls with source head b-3, their
actual Q images, the exact second/third-pair identities, the finite
head-exit bound, and the literal witness (16). Whole-integer reversal
and digit-column carries are implemented independently in this new
checker. The reference stationary-ray machinery is not used.

The unbounded argument is the written proof above; finite profiles do
not establish the theorem by extrapolation. No original reverse-and-add
Lychrel existence claim or short-kernel return exclusion follows.
