# Summary dwell bounds and an actual-image terminal head

Let b=2m+1 be odd, and use retained-width Q and the six-bit summary
Phi from [the spatial interface](center-carry-summary.md). All head
formulas below require width n>=2 and the genuine outside pair
A=x_0+x_(n-1). Write Z=000000 and H=011011.

There are three width-independent conclusions.

* A run of r consecutive Z states satisfies
  2^(r-1)(A_0+1)<=m, hence r<=1+floor(log2(m)).
* A run of r consecutive H states starting with A_0<=b-4 satisfies
  2^(r-1)(b-3-A_0)<=m-2. This case is nonempty only when m>=3.
* In every odd b>=11, an actual Q image with head b-2 has at most
  three further defined Q maps. The bound three is attained in the
  finite controls below. No restriction on retained width is imposed.

Consequently, for b=16t+3, t>=1, an infinite Q orbit of a finite
positive-width seed, if one exists, either visits Z infinitely often
or eventually has summary H and head b-3 at every step. In the latter
case its inward first carry is always one. This is a necessary
dichotomy, not an existence claim or a termination proof.

## 1. Exact head drift during a summary run

For a defined map let epsilon and eta be the inward first and second
addition carries at the outside pair. The inherited
[exact head law](odd-kernel-head-provenance.md) is

    A' = 2A+epsilon+1-2m*[A>=m]-chi,
    chi=[A=m and epsilon=eta=0].                       (1)

The complete wrapper table implies that Z requires 0<=A<=m-1,
whereas H requires m<=A<=2m. These statements also follow directly
by inspecting the two possible incoming first carries at the outside
pair. At A=m-1, Z can have epsilon=0 or one; we do not discard the
latter boundary case. For Z, equation (1) reduces to

    A'+1 = 2(A+1)+epsilon >= 2(A+1).                  (2)

Applying (2) through the first r-1 maps and using A_(r-1)<=m-1
proves the Z bound. It holds for every odd b>=3 and any actual
interior. In particular the infinite alternating-parity Z path in
the containing summary graph cannot be an actual orbit in a fixed base.

For H the exceptional chi is zero: chi=1 would make the outgoing
second carry for incoming first carry zero equal zero, whereas H has
that carry equal one. Put D=2m-1-A=b-2-A. Then

    D'=2D-epsilon,   -1<=D<=m-1 during H.             (3)

For D_0>=2, iteration gives
D_j-1>=2^j(D_0-1), proving the H bound. For an infinite H-only
tail, D cannot be negative, since (3) then strictly decreases it;
nor can D be at least two, by this bound. D=0 can persist only with
epsilon=0 forever, and D=1 only with epsilon=1 forever. Thus an
infinite H-only tail would have one of the two constant heads b-2
or b-3. This argument alone does not exclude either head.

## 2. Image adjacency excludes the b-2 head

Suppose Y=Q(X) has width w>=2, and A(Y)=b-2. It belongs to the
larger language

    Y=U+R_(w-1)(U)+1,  0<=U<b^(w-1).                 (4)

Let its high digit be f in {0,1}, and let k_i be the carries in (4),
with k_0=1 and k_(w-1)=f. The inherited image adjacency identity,
proved in [the image-provenance theorem](odd-summary-image-provenance.md),
gives, since y_0=b-2-f>0,

    y_(w-2)=y_0-1+k_(w-2) >= b-4.                    (5)

The summary of a word with head b-2 is H, for b>=11. Thus QY is
defined, and its next head is b-2+epsilon. If epsilon=1 it immediately
reaches head b-1. We prove that epsilon=0 forces the next inward first
carry to equal one.

For w=2 the interior is empty and direct addition gives

    QY=[b-3,b-3,1]                                   (6)

in low-first digits, independently of the splitting of the source pair.
Its inward carry is one because 2(b-3)>=b. At w=3, the inner digit
is y_(w-2)>=b-4, so 2(b-4)>=b and epsilon=0 is impossible.

For w>=4 let A_1 be the genuine next source pair and r_2 its inward
first carry. Equation (5) and epsilon=0 imply

    b-4<=A_1<=b-1.

The low first carry entering this pair is zero, and its outgoing low
first carry is zero. At A_1=b-1, epsilon=0 also forces r_2=0.
Its first-sum opposite sum is therefore

    U_1=2A_1+r_2>=2b-8>=b.

Both second carries leaving this pair are one. The preceding outside
first-sum opposite sum is U_0=2b-4. Combining the low second digit
of pair one with the high second digit of pair zero yields the new
inner pair

    B_1=(U_1+1-b)+(U_0+1-b)=2A_1+r_2-2
       >=2b-10>=b.                                  (7)

All these inequalities hold for odd b>=11. This genuine output pair
forces the next inward first carry to be one, regardless of the rest
of the word. Thus the only possible head schedule before failure is a
suffix of

    b-2 -> b-2 -> b-1 -> b.                          (8)

At head b-1, Q is defined only if the inward first carry is zero;
then (1) gives next head b. A head at least b makes the first sum
overflow, so no next Q exists. This proves the terminal bound.
The argument uses actual-image provenance at (5). It is not a
termination assertion for every arbitrary word with that head.

## 3. Necessary alternatives for an infinite orbit

For b=16t+3, t>=1, after two maps the inherited image relation has
only the source summaries Z, 000011, 011000, H, 100100, 111100.
The last two are terminal, and 011000 maps to terminal 100100.
An actual image with summary 000011 maps either to Z or to terminal
111100. Hence an infinite orbit, after this initial segment, uses only
Z, 000011, H, with every 000011 followed by Z.

Every such surviving 000011 transition resets the head exactly to zero.
Indeed the inherited two-case preimage table gives either A=m-1 with
inward first carry one, which leads to terminal 111100 for an actual
image, or A=m with epsilon=eta=0. The latter has chi=1 in (1),
and therefore A'=0. This refines the summary edge with an exact head
condition; it does not supply a freely repeatable reset cycle.

If Z occurs only finitely often, the orbit is eventually H-only.
Section 1 leaves the two constant heads, and Section 2 excludes b-2.
The eventual head must therefore be b-3, with epsilon=1 at every map.
If Z occurs infinitely often, every individual Z run still obeys (2),
so it must repeatedly leave Z. No bound on the number of such returns
is proved. The second radial pair and the critical prefix remain
uncontrolled in the eventual-H alternative.

## 4. Verification and scope

Run `python3 -B scripts/verify_odd_summary_dwell_and_head_trap.py`.
The [saved report](../results/odd_summary_dwell_and_head_trap.json)
records complete radial-profile controls, actual integer image traps,
zero-head reset checks, and the longest observed stopping schedules. Its integer summary and
Q implementations are independent of the spatial-interface routines;
the report compares their answers on every enumerated profile.
These controls do not replace the unbounded proofs above. A separate
theory reviewer audited both drift recurrences, the image adjacency
argument, the neutral boundary, and the width-two and width-three cases;
the width-two output was corrected to (6) before verification.

The logarithmic bounds are necessary; optimality is not asserted.
All terminal claims here concern auxiliary retained-width Q, not
ordinary reverse-and-add iteration. Universal short-kernel return
exclusion and ordinary Lychrel existence remain unresolved by this work.
