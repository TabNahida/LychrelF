# Exact intermediate words at the first critical prefix

Let `b=2m+1>5` admit a stationary Q root word S and have at least
one critical site. Let j be its first critical index, numbered from
zero, and put `p=j+2`, `T=S[:p]`. Write `X -> Y` for the unrestricted
length-p prefix relation of
[critical-prefix-entry-languages.md](critical-prefix-entry-languages.md).
Its terminal carry state is unrestricted. Each edge has a finite-tail
realization, but two consecutive edges can require different tails.

This note classifies the intermediate prefix C in every relation chain
`W -> C -> T`. Both C and W have length p and consist of radial pair
sums. The statement does not assert that W, C and T occur consecutively
on one finite retained-word trajectory.

Let ell be the number of consecutive reference classes B or C immediately
preceding site j. Thus sites `j-ell,...,j-1` are unequal-carry classes,
and site `j-ell-1` is an equal-carry class. The latter index exists,
because the root has class A. Set `sigma=-1` at critical A and
`sigma=+1` at critical D. Let `d_i` denote the reference first high
carry at site i.

**Theorem.** Exactly `3(ell+1)` words C can occur. They are:

1. T itself.
2. T with `sigma*m` added at positions `j-1,j`, with the option of
   also adding `sigma*m` at `j+1` (two words).
3. For each `j-ell-1 <= i <= j-2`, add `(2*d_i-1)*m` at position i.
   Then choose one of three endings: no further change; add `sigma*m`
   at j; or add `sigma*m` at both `j,j+1`.

The theorem applies to either parity of m. If m is even, the predecessor
of a critical state is equal-carry, so ell=0 and there are exactly three
words. Indeed the stationary parity relation
`m=r_j=c_(j-1)+d_j (mod 2)`, together with
`d_j=c_j=d_(j-1)`, forces `c_(j-1)=d_(j-1)`.
For example, the count is 3 in base 65, 12 in base 75, 9 in
bases 51, 147 and 515, and 6 in base 767. These examples are controls;
the proof below is uniform in the base and prefix length.

## 1. The inherited local facts and the new endpoint

Use the reference notation from
[odd-stationary-preimages.md](odd-stationary-preimages.md):

    r_i=k_i+d_i-c_i,  s_i=r_i+r_(i+1),  r_0=1.

The normalized ranges are A: `[0,m]`, B: `[m+1,2m-1]`,
C: `[1,m-1]`, D: `[m,2m]`. Only critical A and D have r=m.
The values 0 and 2m occur only immediately after their respective
critical sites. The bit proof for one inverse step is local, so it
applies to T, whose only critical three-bit neighborhood is entirely
included. Consequently every C in `Pre(T)` has

    C_i=s_i+m*epsilon_i,
    epsilon_i=beta_i+d_i-1,   beta_i in {0,1}.          (1)

The critical A rule says that beta_j=1 requires both neighbors 1;
the critical D rule says that beta_j=0 requires both neighbors 0.
No other triple is present. All allowed bit prefixes extend to full
legal bit words, because critical neighborhoods are disjoint.

For a raw path `W -> C`, set

    h_0=0,  h_(i+1)=epsilon_i-h_i,
    rho_i=pending_i+e_i-f_i.                          (2)

The local three-height theorem gives `h_i in {-1,0,1}`. The dead-switch
argument in [odd-live-preimage-strips.md](odd-live-preimage-strips.md)
shows that a first second-carry switch has no next edge and can only
land at reference value `r=m-1` or `m+1`. Here the last reference value
is

    r_p=2m-1 after critical A,  r_p=1 after critical D. (3)

For a stationary-positive base b>5 one has m>=4: the root A(k=1)
must advance to B(k=2m-4), whose range requires m>=4. Neither value
in (3) equals m-1 or m+1. Therefore no switch can occur even on the
last edge of this prefix. Every accepted path satisfies the exact lift

    rho_i=r_i+m*h_i,       E_i=f_i.                   (4)

The aligned digit equations sharpen the range to `0<=rho_i<=2m`.
Indeed `u+v=rho'+2m*f`; rho'=-1 would make this sum negative when
f=0, or make the output low digit negative when f=1. The symmetric
endpoint rho'=b is likewise impossible. These are local facts; they
do not require completion to the whole stationary period.

## 2. Four modes give the complete list

On reachable paths, the recurrence, range in (4), and reference class
transitions give the following modes, as the induction below shows:

| Mode | Reference class and height |
|---|---|
| U | Any reference class, h=0 |
| N | B with h=-1, or C with h=+1 |
| P | Critical A with h=-1, or critical D with h=+1 |
| V | Postcritical A(r=0) with h=+1, or D(r=2m) with h=-1 |

The notation V here is the postcritical mode, not a retained word.
Starting in U, a nonzero epsilon has sign `2*d_i-1`. The next
reference low first carry is d_i. Thus a nonzero next height leads
to N, or to P if the next reference class is equal-carry; its range
forces that equal-carry target to be critical. So U leads only to
U, N or P.

In N, choosing nonzero epsilon would give height +2 or -2. Hence
epsilon=0, and the height changes sign. N can persist through unequal
classes or enter P; any other equal-carry target violates (4). Before
the first critical site there is no way to leave N and remain legal.
It follows that a surviving N entry occurs precisely at one of the
edges `i=j-ell-1,...,j-2`. It changes C only at that entry position,
and reaches P at j. The other way to reach P is directly from U on
edge j-1, changing C there by sigma*m.

At P, choosing epsilon=sigma yields U at the postcritical site;
choosing epsilon=0 yields V. If P was entered directly from U, the
left neighbor is changed. The critical triple then forbids an
unchanged critical symbol. Hence that branch must change position j,
and may either leave j+1 unchanged or change it by sigma*m. These are
the two words in item 2.

If P was entered from N, the left neighbor is unchanged. An unchanged
critical symbol is allowed only when j+1 is also unchanged. This is
the V branch: at V any nonzero epsilon would produce height of
absolute value two, so the unchanged next symbol leads to N at the
final boundary. Alternatively, changing the critical symbol leads
to U, where the postcritical symbol may be unchanged or changed.
These are exactly the three endings in item 3.

Finally, a path that stays in U before j must keep the critical symbol
unchanged: changing it would put the postcritical lift outside
`[0,2m]`. Its critical triple then also keeps j+1 unchanged, producing
T. There are no other modes or entries, which proves necessity.

## 3. Every listed word has a predecessor

For each listed word, equation (1) determines a legal bit prefix.
The preceding mode description gives its heights and shows that
`rho_i=r_i+m*h_i` stays in `[0,2m]`. More specifically, on the
whole prefix including both boundaries:

    first critical A: rho_i never equals 2m;
    first critical D: rho_i never equals 0.           (5)

Before j, unshifted reference values avoid both endpoints. In mode N
the shifted ranges are `[1,m-1]` in B and `[m+1,2m-1]` in C.
At critical A the possibilities are m or 0, with postcritical lift
0 or m and final lift 2m-1 or m-1. At critical D the possibilities
are m or 2m, with postcritical lift 2m or m and final lift 1 or m+1.
This proves (5) directly.

We construct a raw path `W -> C` without assuming any first-carry
rigidity. Set the constant second high carry

    f=1 at first critical A,  f=0 at first critical D.

Start at raw root `(a,d,e,f,pending)=(0,0,1,f,f)`.
For each edge, writing R=rho_(i+1), choose

    A=d,     D=(R-a) mod 2,     E=F=f,
    x=(R-a-D)/2+b*d+m*f,
    u=(R+a-D)/2+m*f,  v=(R-a+D)/2+m*f.              (6)

The next first carry pair is `(A,D)`. The parity choice makes all
entries integral. The halved terms of u and v lie in `[0,m]`, so
both first-sum digits are legal. For f=1, the only possible excessive
input x is `4m+1`, requiring R=2m and a=D=0,d=1; (5) excludes it.
Its lower bound is at least m-1. For f=0, the only possible negative
input is -1, requiring R=0 and a=D=1,d=0; again (5) excludes it.
Its upper bound is `3m+1<=4m`. Thus `0<=x<=2b-2` throughout.

The next pending digit is R and the low output digit is `R+e-f`.
After the first edge, e=f, so both are R. At the root with f=1
this also holds. At the root with f=0 the low digit is R+1;
the first normalized value is either `2m-3` or `m-3`, so this digit
is legal for m>=4. Root pending is zero in this case, making the
emitted pair R+1, exactly `rho_0+rho_1`. At every later edge the
emitted pair is `rho_i+rho_(i+1)=C_i`. Direct substitution into
the four raw column equations verifies (6). Every final carry state
is accepted, so this constructs W for every listed C.

The old one-step bit construction supplies `C -> T`, proving
sufficiency. By the constant-tail closure lemma, each of these two
edges separately has a finite retained-word realization. Their tails
are not required to agree under Q.

The count has no multiplicities. T has empty defect support. The two
pulse words first differ at j-1 and differ from each other at j+1.
Every word in item 3 first differs at its particular i<=j-2; for
that fixed i the three endings have distinct supports. Every listed
offset is nonzero. Therefore the number is `1+2+3*ell` exactly.

## 4. Consequence and verification

Every necessary entry path to T of depth at least two has its
penultimate prefix in this explicit list. If that path avoids T
before its final vertex, only `3*ell+2` words remain. This reduces
the first intermediate layer for further inverse analysis; it gives
neither a bound on entry delay nor a compatible short-kernel orbit.

The verifier implements a separate raw column inverse, with no
height restriction or switch deletion, and projects all accepted
two-step paths onto C. It checks the complete language against the
explicit list in a bounded collection of critical A/D and even/odd m
bases. It also records the constructive path (6) for every listed
word and closes each path with a finite tail for an independent
whole-integer Q check. These are finite controls of the uniform
proof, not its replacement.

The constructor's digit and input bounds are additionally certified
over the unbounded domain m>=4. Writing `R=2q+r`, the sixteen choices
of `(f,r,a,d)` give exact affine bounds on q. Each inequality is
minimized at an endpoint of that interval and then checked on the
entire half-line in m by its slope and value at m=4. The root's two
special low digits are checked in the same way. The bounded language
controls cover ten bases, sixty intermediate words, and 120 separately
closed literal edges.

Run `python3 -B scripts/verify_critical_prefix_two_predecessor_projection.py`.
It writes only
[its new report](../results/critical_prefix_two_predecessor_projection.json).
No inherited evidence or orbit census is regenerated.
