# A second digit-sum condition for arbitrary schedules

Consider a one-constant-run reverse-and-add return of period p
and total length growth g in base b. Both ends have arbitrary
finite width. Define

    n=b-1,    L=2^(p-1),    B=2^p-1,
    M=gcd(n,B),              N=gcd(n,B M).

The [ordinary digit-sum condition](one-run-reverse-automaton.md)
requires M to divide gd, where d is the initial middle digit.
There is a second necessary congruence, with modulus N. It can
force **unequal outgoing carries at symmetric columns**, even
when the first congruence is silent about carries. Such an event
is possible only at an opposite digit sum exactly n.

The result uses actual carry differences. Dropping them would
discard real Lychrel families. Two examples are base 197 and
base 44,426.

## 1. Statement

Fix a common stable cut, moving each phase into its constant
interior. Index temporal phases i from 0 to p-1 and put

    w_i=2^(p-1-i),       d_i=2^i d mod n,       e_i=floor(2d_i/b).

The middle digits are nonextreme. Indices on the d's wrap around.
Call a row ordinary if the numeral length stays the same, and
overflowing if it grows by one.

Compute these quantities from the **middle and schedule only**,

    v_i = 0 on ordinary rows,     d_(i+1) on overflows,
    P_0 = 0,      P_(i+1) = 2 P_i+v_i,      S=P_p,
    X = sum_ordinary w_i e_i + sum_overflows w_i P_i.

At each radial depth j strictly outside the cut and each time i
let epsilon_(j,i) be the outgoing high carry minus the outgoing
low carry of the two opposite columns. The high carry here is
the bit sent to the next more significant place, including the
new leading one on the first pair of an overflowing row.
Write E for the total weighted correction

    E = sum_j sum_i w_i epsilon_(j,i).

**Theorem.** Every such return satisfies

    S = 0 modulo M,        g L S - B X = B E modulo N.           (1)

The first congruence is equivalent to M dividing gd. The second
can restrict E modulo N/M even when B does not divide n. There
is no requirement that g be invertible. The correction is
unchanged by adding arbitrary stable padding layers. The theorem
does not require palindrome avoidance.

## 2. Proof by transporting a single layer

Use [deferred cuts](base13-one-run.md#3-an-exact-smaller-graph-for-arbitrary-boundary-widths).
Primes indicate the previous cut farther **outwards**. In one
layer let q_i denote the input opposite sum. Write t_i for the low
carry into the inner cut and a_i for the outgoing high carry.
On ordinary rows let h_i denote the high carry at the inner cut,
so a_i=h'_i. On overflows let Z_i=q_i-b a_i be the inner offset.
Define a vector on the cut, also away from the stable middle,

    v_i = t_i-h_i on ordinary rows,     Z_i+t_i on overflows.

Use the same formulas for P_i,S as above and set

    X = sum_ordinary w_i h_i + sum_overflows w_i P_i.

At the exterior all v_i and ordinary h_i are zero. At stability
these definitions give exactly Section 1. The two digit equations
at both kinds of step now have the same sum identity,

    q_(i+1) = 2 q_i + v'_i-v_i - n(t_i+a_i).                   (2)

Indeed on an ordinary row the two digits are q_i+t'_i-b t_i
and q_i+h_i-b a_i. On an overflow they are q_i+t'_i-b t_i and
Z'_i+a_i. Substitution yields (2), including at the exterior and
at all neutral sums.

Multiplying by w_i and summing gives

    S-S' = B q_0 - n sum_i w_i(t_i+a_i).                       (3)

Consequently S=0 modulo M all along the path. At stability each
overflow contributes w_i d_(i+1)=2^p d=d modulo M, proving the
first part of (1).

Iterate (2) only up to phase i to obtain

    q_i = 2^i q_0 + P'_i-P_i modulo M.

Write epsilon_i=a_i-t_i. On overflows v_i=q_i-n a_i-epsilon_i.
On ordinary rows v_i=h'_i-h_i-epsilon_i. Substitution into S gives

    S = g L q_0 + X'-X - sum_i w_i epsilon_i modulo M.

Since S=0 modulo M, multiply this relation by B and use (3).
Both n and B M are divisible by N, so

    g L(S-S') - B(X-X') = B sum_i w_i epsilon_i modulo N.

Now sum from the exterior to the stable cut. This proves (1).
Finally gcd(B,N)=M, which gives the stated modulus for E.

When g=1, the [single-overflow argument](one-overflow-congruence.md)
eliminates the correction if B divides n. Multiple overflows
behave differently.

## 3. A decimal corollary without a period cutoff

Suppose b=10 and p=2j with 3 not dividing j. Then M=3,N=9.
Only initial middle digits 3 and 6 are possible. Write z=1 for
initial digit 3 and z=-1 for initial digit 6. Let u count the
overflows taken when the input middle is 6. Modulo three we have

    S/3 = g z,     X = z(j-u),     L = -1,     B/3 = j.

Indeed w_i alternates between -1 and 1, and all the stable-prefix
values P_i are multiples of three. For the last equality expand
4^j=(1+3)^j modulo nine. Thus every path has

    j E = -z (g^2+j(j-u)) modulo 3.

In particular if no symmetric columns have unequal outgoing
carries, u must equal j modulo three for 3 dividing g and -j
otherwise. This condition can force a carry event at arbitrary
periods. It does not exclude decimal trajectories in general.

## 4. Two necessary nonzero corrections

At period four with schedule 0101, n=25k and d=n/5 we have

    S=17n/5,     X=2+8n/5.

Reducing (1) modulo 25 gives **k+E=3 modulo 5**.
In base 44,426 we have k=1777, requiring E=1 modulo 5. The
[period-four seed](period-four.md) has just two unequal outgoing
pairs, both at zero-based depth 6,208. At time 2 the difference
is +1 and at time 3 it is -1. Thus E=2-1=1. In base 25,826
two differences -1 occur at times 1 and 3 and depth 2,377.
Their total E=-5 vanishes modulo five. A zero residue alone
cannot prove that carries agree.

In base 197 take schedule 010101, d=28. Here M=7, N=49, S=2044,
X=1912 and the left side of the second congruence has residue 14.
Since B=63, this forces E=1 modulo 7. The [shortest family](base197-one-run.md)
has E=-13. Inserting any of its arbitrary code loops must preserve
the required residue. The same obstruction applies to any ends
with the same schedule and middle.

The [literal verifier](../scripts/verify_one_run_transport.py)
recovers each individual carry by ordinary addition from the low
end. It checks (2), (3), the prefix calculation and the accumulated
congruence at every cut. The [report](../results/one_run_transport.json)
covers 250,937 radial layers and 948,141 opposite column pairs
across the 200 selected bases. Its defect triples are depth,
phase and signed difference. These checks illustrate the theorem.
The proof itself is uniform in b, p, g and the width.

```sh
python3 -B scripts/verify_one_run_transport.py
```
