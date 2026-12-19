# Exact fixed heads from auxiliary Q into compressed P

## 1. A transport theorem in infinitely many even bases

For every integer j>=2, set

    M=4^j,    b=2M-6,    L=2j.

There is an explicit literal head H of L digits on each side such that

    P(H[c])=H[Q(c)] whenever Q(c) is defined.                  (1)

The head is independent of the center value and retained width. The
identity holds also for an empty center. Every actually defined Q
trajectory can therefore be transported into a P trajectory with the
same fixed head at every step. The first bases are 26,122,506,2042,8186.

The maps retain leading zeros and increase width by one:

    P(c,m)=(h+R_m(h),m+1),   h=c+R_m(c)+1<b^m;
    Q(c,m)=(s+R_m(s)+1,m+1), s=c+R_m(c)<b^m.

The result supplies a missing exterior embedding, not an infinite Q
seed in these bases. No new ordinary Lychrel number is claimed. There
is also a sharp distinction between this conditional transport and
equality of the inner and outer source domains: the latter is false.

An additional small head in base three yields a uniform result:
**every finite ternary Q orbit has at most eight successful maps**.
This is an upper bound, not a claimed sharp maximum.

## 2. General block criterion for a literal fixed head

Let S=(s_0,...,s_(L-1)) be opposite digit sums read outside inward, and
K=b^L. Put

    U=1+sum s_i*b^i,    V=sum s_i*b^(L-1-i).

Suppose

    0<=U,V<K,
    U+R_L(V)=K+D,       0<=D<K,
    V+R_L(U)=bJ,        0<=J<K,                              (2)

and the opposite sums of the literal low block D and high block J are
exactly S. Define

    H(c,m)=(J*b^(m+L)+c*b^L+D, m+2L).                       (3)

Take any source split of S around c and write A=b^m. Its incremented
first sum is

    V*b^(m+L)+(c+R_m(c))*b^L+U.

When the inner Q domain holds, the three blocks fit without overlap
or overflow. Reversing and adding, then using (2), gives

    J*b^(m+L+1)+(c+R_m(c)+R_m(c+R_m(c))+1)*b^L+D.

This is precisely H[Q(c)], proving (1). In particular every legal
initial exterior split lands in the same literal head (3) after one
map. For subsequent steps, (3) is a fixed literal split, not merely
a radial equality. This distinction is necessary for an actual orbit
embedding. The center term is at most 2A-1 and fits m+1 digits.

## 3. The explicit infinite family of head words

For r=0,...,j-2, append the pair

    (b-2*4^r-1, b+4^(r+1)-1).

Finish with

    (b-M/2, b/2).                                           (4)

The resulting word S_j has length 2j. Examples are

| j | Base | Radial head |
| ---: | ---: | --- |
| 2 | 26 | 23,29,18,13 |
| 3 | 122 | 119,125,113,137,90,61 |
| 4 | 506 | 503,509,497,521,473,569,378,253 |

To prove (2) for every j, use the exact paired-column states
(c,d,e,f,k), whose first two carries belong to the first addition,
the next two to the second, and whose pending high output digit is k.
The local equations are

    u=s+c-b*c',    v=s+d'-b*d,
    a=u+v+e-b*e',  k'=u+v+f'-b*f,    output=a+k.

P begins at (1,0,0,1,1). For q=4^r, the first two columns in (4) give

    C_q=(1,0,0,1,2q-1)
      --(b-2q-1)/(b-2q-1)--> B_q=(0,1,1,0,b-4q)
      --(b+4q-1)/(b+4q-1)--> C_(4q).

On the first edge u=v=b-2q and a=k'=b-4q. On the second edge
u=v=4q-1 and a=k'=8q-1. Since 1<=q<=M/16 and M>=16, all digits
lie in [0,b-1]. This checks every internal iteration, with no bound
on j. In particular, these edges have the claimed carries and emit
exactly their input symbols.

After those j-1 pairs, the state is C_(M/4), with k=M/2-1. The last
two edges are

    (1,0,0,1,M/2-1) --(3M/2-6)/(3M/2-6)-->
    (0,0,1,1,M-4)   --(M-3)/(M-3)-->
    (0,0,1,1,1).                                           (5)

For the first edge in (5), u=3M/2-5, v=3M/2-6, a=M-5, k'=M-4.
For the second, u=v=M-3 and a=k'=1. The digit bounds again follow
from M>=16. The final state is Q's terminal-carry-one boundary root.
Choosing the other inward high second carry on the last edge gives
the terminal-carry-zero root (0,0,1,0,0), with the same emitted symbol.
Both possible actual Q terminal carries are therefore covered.

The first-addition carries at the head's inner boundary are zero,
giving U,V<K. The second low carry is one, giving U+R(V)=K+D.
The final pending high digit equals its inward high carry; hence the
unshifted high sum has remainder zero modulo b, giving V+R(U)=bJ.
Stationarity of every emitted pair gives the final opposite-sum
condition in Section 2. This proves the infinite-family identity.

## 4. A subfamily with compatible stationary rays

A head does not force Q to have a stationary ray: base 26 is an
example where the head exists but that Q ray is obstructed. There is,
however, an infinite subfamily where both necessary ray structures exist.
Take

    j=3 modulo25, j>=3.

Then 251 divides N=2b+7=4^(j+1)-5, since 4^25=1 modulo251 and
4^4=5 modulo251. Also 2^50=1 modulo251 whereas 3^50=219 modulo251.
Every signed power of two has fiftieth power one, so 3 cannot be
a signed power of two modulo251, or modulo its multiple N. The
[frozen all-base P criterion](stationary-arithmetic-classification.md)
therefore guarantees a stationary P ray in every base of this subfamily.

For Q, the relation 5=4^(j+1) modulo N makes its doubling start
10 a power of two. Its orbit reaches one and cannot first reach
either signed three, because three is outside the signed-power subgroup.
The [even Q criterion](auxiliary-even-stationarity.md) therefore gives
a critical-tail escape. Base 122 is the smallest member of this
subfamily; the next members are much larger. This is compatibility of
necessary exterior structures and an exact center embedding, not a
construction of an indefinitely surviving finite Q center.

The exponent test does not require proving 251 prime or dividing by
three. The numerical congruences are finite exact identities; the
argument in j uses exponent reduction and the fixed divisor.

## 5. Why stationary root-cycle Q buffers do not directly supply these heads

In odd bases no P stationary ray exists. A stationary P-to-Q head
followed by an infinite stationary Q root-cycle ray would supply one,
so this combination is impossible.

For even bases b>=4, use the frozen coordinate w modulo N=2b+7.
The P root has w=2. Every ordinary continuation follows w->-2w;
the exceptional states shortcut two such steps, and optional critical
self-loops do not change w. Thus every reached live coordinate lies
in the multiplicative -2 orbit of two. A Q root-return cycle, in
contrast, avoids the exceptional coordinates and both obstruction
coordinates. Its complete -2 orbit cannot contain two: the two-step
modular predecessors of the self-loop coordinates +/-1 are the exceptional
coordinates, and the predecessor of two is -1. Such an orbit would
therefore contain an exception. Hence no stationary head can reach
the root of a Q root-return cycle. Base two has no Q root-return
cycle and is not an omitted positive case.

This excludes this particular stationary direct-head mechanism for
root-cycle Q buffers. It does not exclude temporally varying heads,
other center maps, a moving head length, or Q orbits without such a
stationary exterior. The complementary all-twos obstruction in base
four is a separate theorem with its own stronger temporal scope.

## 6. A uniform ternary Q lifetime bound

For b=3, the one-pair word S=(1) has U=2, V=1, D=0, J=1.
Consequently H(c)=1 c 0 satisfies (1). Moreover P(H[c]) is always
defined, including when Q(c) fails. Explicitly, with A=3^m,

    H[c]+R(H[c])+1 = 3A+3(c+R_m(c))+2 < 9A.

The inequality uses c+R_m(c)<=2A-2, so its right-hand side is at
most 9A-4. The full source width is m+2. This includes m=0.

The [frozen all-width ternary P bound](odd-core-descent.md) is nine
successful maps. If Q completed nine maps from c, identity (1) would
transport those nine into P(H[c]); the guaranteed extra outer map
would be a tenth, a contradiction. Thus Q completes at most eight
maps from every finite source. A finite width census is a control,
not the proof of this upper bound. No ordinary ternary termination
claim follows from this auxiliary result.

## 7. Evidence and reproduction

The module and scripts in the new auxiliary-head-embeddings package
record the finite carry paths, normalized constants, literal controls
of three exterior splits, a complete stationary head search through
base 200, and complete ternary lifetime profiles through width nine.
Large-index family controls include j=28 and j=53, both in the
compatible-ray subfamily. They are controls of the unrestricted
construction, not its justification.

The complete stationary search has 199 base graphs, 32,753 reachable
carry states, and 29 bases admitting a head. The independent validator
rebuilds edges by enumerating all sixteen inward carry quadruples and
eliminating the input sum, instead of calling the producer's transition
function. It checks twenty affine column identities in the independent
variables M and q. Digit inequalities, induction, and the use of the
frozen P lifetime theorem remain written proof obligations.

Independent literal column additions check all 600 recorded transport
cases and all 29,524 ternary sources through width nine. The ternary
maximum successful counts at widths zero through nine are
`2,5,4,4,4,5,4,5,5,6`; these values do not prove the all-width bound.
Rejection tests include a false carry path, a changed literal head,
false nonexistence or minimality, and unsupported scope extensions.

```sh
python3 scripts/certify_auxiliary_head_embeddings.py
python3 scripts/validate_auxiliary_head_embeddings.py
python3 -m unittest tests.test_auxiliary_head_embeddings -v
```

The [certificate](../results/auxiliary_head_embeddings_certificate.json.gz)
binds this proof and the relevant source files. Its
[independent report](../results/auxiliary_head_embeddings_validation.json)
records the exact verification scope. Neither a matching finite search
nor a necessary stationary ray is used as a substitute for an actual
infinite finite-center orbit.

The baseline being preserved is
`results/auxiliary_checkpoint_verification.json`, SHA-256
`659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1`.
Its 1169 non-overview bindings are immutable in this step. No frozen
source, proof, or artifact is changed. The main unresolved obligation
for this route is now an actual infinite Q center in a compatible
base, followed by any further palindrome-avoidance argument required
by an ordinary reverse-and-add construction.

## 8. The critical-tail center is the raw core with one leading digit

The [even-base investigation](even-auxiliary-growth.md) reduces a
critical-tail Q architecture to a partial map, here denoted F_crit to
distinguish it from the raw core:

    h=c+R_n(c)-b^n,
    F_crit(c,n)=((b-1)b^n+h+R_n(h)+1,n+1),
    domain: h>=0 and h+R_n(h)+1<b^n.                         (6)

This apparent new center problem retains the complete raw core
persistence problem. For any base b>=2, define

    I_b(v,m)=((b-1)b^m+v,m+1).

The raw core is

    z=v+bR_m(v)+(b-1)-b^m,
    F_raw(v,m)=(z+R_(m+1)(z)+1,m+1),
    domain: z>=0 and z+R_(m+1)(z)+1<b^(m+1).                (7)

The bound z<b^(m+1) is automatic: z<=b^(m+1)-2. Since
R_(m+1)(I_b(v))=bR_m(v)+(b-1), its first normalized sum in (6) is
exactly z. Hence the two source domains are equivalent, and

    F_crit(I_b(v,m)) = I_b(F_raw(v,m))                      (8)

on that domain. This includes m=0, v=0; no leading-zero deletion is
used. Both output widths on the left and right are m+2.

Every actual F_crit output has leading digit b-1 and a remainder
strictly below the corresponding power of b. It is therefore already
in the image of I_b. Consequently existence of an infinite finite-seed
F_crit orbit is equivalent to existence of an infinite finite-seed raw
core orbit: one direction uses (8), and the other discards just the
first F_crit step and then removes the fixed leading digit.

This is an exact reduction in every base. It does not establish either
existence or termination. In particular, searching for an infinite
F_crit center in base122 is not an independently simpler persistence
problem merely because it arose from the auxiliary Q tail. Other Q
families remain a distinct option. The implementation separately checks
both domain branches on all raw sources of widths zero through three
in bases two through sixteen; these controls do not replace (8).
