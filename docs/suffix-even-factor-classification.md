# Every even direct-form factorization reduces to an unshifted odd root

## Result and scope

The preceding [dyadic theorem](suffix-dyadic-form-irreducibility.md)
left open whether a non-dyadic multiplier could supply new rational
factors of the actual center numerator. There is an exact answer.
Retain a canonical suffix length k>=2, an integer column r, and positive
nonsquare discriminant Delta. For every even multiplier ell=2h>=2 and
every integer shift delta, the direct homogeneous form G is reducible
over Q **if and only if** there exist an odd prime p and a rational q such
that

```text
p divides h,  p divides delta,  P_p(q)=w.                 (1)
```

Here w=4r/4^k in the odd case, w=-8r/4^k in the even case, and P_p is
the unshifted odd Lucas multiplication polynomial. In particular an
odd multiplier hidden inside a shifted form cannot create an independent
factorization mechanism: it must divide the shift too.

For k=2 through 8, every nonsplit reducible case has p=3 and 3 divides
J=ell*m+delta. Its entire applicable index progression is already
forbidden modulo three. Thus **no proper rational factorization of any
even direct form, with any shift, advances the nonsplit classification
at these lengths**. This does not rule out bounds using an irreducible
form, other coordinates, or other arithmetic methods.

For arbitrary lengths, (1) is a finite, provably complete rational-root
test for each column. Each successful test yields a genuine integer
factorization and an explicit index bound, derived below. At length nine
the known quintic root gives the new concrete bound (20), without any
claim about its suffix support or digit feasibility. No new all-index
forms are excluded: the seven-edge unresolved count stays 204,058,308.

## 1. The exact direct form and its root field

Use

```text
U0=0, U1=1, U_(j+2)=U_(j+1)-4U_j, V_j=2U_(j+1)-U_j,
L=4^k, s=sqrt(-15), lambda=(1+s)/4,
D=4-15w^2=4Delta/L^2,
lambda^delta=(A+sB)/2, A^2+15B^2=4,
(v+su)^ell=E_ell+sO_ell, N=v^2+15u^2,
G=A O_ell+B E_ell-w N^h.                                  (2)
```

The [direct-form identity](suffix-dyadic-form-irreducibility.md) is

```text
G(U_m,V_m)=2^(ell-delta)*(U_J-w*2^J), J=ell*m+delta.       (3)
```

The right side equals -2^(ell-delta) C_n for odd centers and
+2^(ell-delta) C_n for even centers when J has its canonical phase.
Thus these are factors of the desired residual itself.

Put K=Q(s), E=Q(sqrt(D)), F=K E and

```text
c=lambda^(-delta)*(sqrt(D)+sw)/2.
T=(z+s)/(z-s), z=s*(T+1)/(T-1), z=v/u.                    (4)
```

One branch of G(1,z)=0 is T^h=c. The other branch conjugates sqrt(D).
All these T have absolute value one, and T=1 is impossible: it would
give w=B and D=A^2. Every resulting z is real. At a root in the chosen
branch the exact trace recovery is

```text
sqrt(D)=(A E_ell(1,z)-15B O_ell(1,z))/(z^2+15)^h.          (5)
```

It follows that E is contained in Q(z) and F(T)=Q(z,s). The latter
extension has degree two over the real field Q(z). Consequently

```text
[Q(z):Q]=2[F(T):F].                                      (6)
```

The form has degree 2h because its leading coefficient B-w is nonzero.
Equation (6) proves that G is irreducible over Q exactly when X^h-c is
irreducible over F. This equivalence needs no assumption that h is dyadic.

## 2. An elementary binomial criterion for this target

The relative norm is

```text
Norm_(F/K)(c)=-lambda^(-2delta).                          (7)
```

Since -1 is not a square in Q(sqrt(-15)), both c and -c are nonsquares
in F. Here is the remaining elementary binomial argument, included to
avoid importing a general irreducibility criterion without its proof.

For a prime p, X^p-a is reducible over a characteristic-zero field only
if a is a p-th power. Indeed, a monic proper factor has degree d with
1<=d<p. If b is its constant coefficient, the product of its roots gives

```text
((-1)^d b)^p=a^d.
```

Choose integers e,f with de+pf=1. Then
`a= [((-1)^d b)^e a^f]^p`. The converse follows from the difference
of powers. This argument includes p=2.

Starting with a root t of an irreducible X^m-c, its norm is
`Norm(t)=(-1)^(m+1)c`. If p is odd and t were a p-th power in F(t),
then c would be a p-th power in F, since the sign is itself a p-th
power. Thus adjoining a p-th root of t has degree p whenever c is
not a p-th power in F. For successive factors two, the same argument
uses the nonsquareness of c at the first step and of -c thereafter.
Factoring h into primes therefore proves

```text
X^h-c reducible over F
  iff c is a p-th power in F for some odd prime p dividing h. (8)
```

There is no unaddressed exceptional factor-four case: the simultaneous
nonsquareness of c and -c is precisely what controls every quadratic step.

## 3. A split-prime valuation forces the shift to divide

Suppose c=d^p for an odd prime p. Applying (7) gives a p-th power in K
equal to -lambda^(-2delta). There is a 2-adic embedding of K in Q_2
under which lambda has valuation one. To see it directly, let alpha be
the root congruent to zero modulo two of

```text
alpha^2-alpha+4=0.
```

Its derivative is odd, so at each binary precision exactly one of the
two lifts is again a root. This constructs alpha in Z_2. The identity
`alpha*(alpha-1)=-4` gives v2(alpha)=2. Sending s to 2alpha-1 sends
lambda to alpha/2, whose valuation is one. Every nonzero element of K
then has integral valuation. Taking valuations of the relative norm gives

```text
p*v2(Norm(d))=-2delta, hence p divides delta.             (9)
```

This works for negative shifts as well as positive ones. No finite shift
range is imposed. After removing the p-th power lambda^(-delta), the
condition becomes that zeta=(sqrt(D)+sw)/2 is a p-th power in F.

## 4. Every odd root descends to a rational scalar coordinate

Write eta^p=zeta. Let sigma negate sqrt(D) and fix s, and let tau be
complex conjugation, fixing sqrt(D) and negating s. The only roots of
unity in K are +/-1: a root of unity in a quadratic field has rational
integral trace in {-2,-1,0,1,2}; the other possible fields are Q(i) or
Q(sqrt(-3)), neither of which is K. Therefore

```text
(eta*sigma(eta))^p=-1  implies eta*sigma(eta)=-1,
(eta*tau(eta))^p=1    implies eta*tau(eta)=1.              (10)
```

The second norm is a positive real number, so no root-of-unity ambiguity
occurs. The two involutions commute, and (10) gives sigma*tau(eta)=-eta.
In the basis 1,s,sqrt(D),s*sqrt(D), this forces

```text
eta=b*s+d*sqrt(D), b,d rational,
15b^2+Dd^2=1.
```

Set q=2b and t=2d*sqrt(D). Then

```text
eta=(t+sq)/2, t^2+15q^2=4, P_p(q)=w.                    (11)
```

Here t is nonzero: otherwise 15q^2=4 would have a rational solution.

Conversely define the rational polynomials P_p,Q_p by

```text
((t+sq)/2)^p=(t Q_p(q)+s P_p(q))/2,
(4-15q^2) Q_p(q)^2+15P_p(q)^2=4.                        (12)
```

If a rational q satisfies P_p(q)=w, then D>0 makes Q_p(q) nonzero.
Taking t=sqrt(D)/Q_p(q) gives an element eta of F whose p-th power is
zeta. If also p divides delta, then lambda^(-delta/p)*eta is a p-th
root of c in F. Equations (6), (8), (9), and (11)--(12) prove (1) in
both directions.

## 5. Complete denominator bounds and the short-length obstruction

The [odd-multiplier note](suffix-odd-multiplier-obstruction.md) proves
the needed rational-root bounds. For completeness, its mechanism is:
the leading coefficient of P_p is (-15)^((p-1)/2), and the coefficient
of q^(2i+1) is divisible by 15^i. Any odd prime in the reduced denominator
would make the leading term uniquely have the least, negative valuation;
it cannot cancel to give the dyadic target w. Thus q=a/2^j with a odd.
The odd leading coefficient then gives v2(P_p(q))=-pj. Positivity in
(11) bounds the numerator. Since w is nonzero in a nonsplit column,

```text
j>=1, 15a^2<4*2^(2j),
pj<=2k-2 [odd], pj<=2k-3 [even].                         (13)
```

An integer q cannot satisfy the strict real bound except q=0. For j=1
or 2 the only possibilities are +/-1/2 and +/-1/4; their conic
discriminants are squares. Equation (12) then makes D square too.
Consequently a nonsplit column requires j>=3. When k<=8, the budget
in (13) is at most 14, forcing the odd prime p to equal three.

Now P_3(q)=3q-15q^3 and the denominator is dyadic, so integral r is
divisible by three. Conditions p|h and p|delta imply 3|J. The recurrence
modulo three has U residues 0,1,1,0,2,2, so 3|U_J and hence 3|C_n.
But the frozen primitive-center condition is

```text
C_n divides 25*odd_part(abs(Q)), Q=1 modulo three.       (14)
```

It forbids every such index. This proves the all-even, all-shift
short-length obstruction, including arbitrarily large multipliers.

At k=7 the complete nonsplit column list is

```text
odd:  r=+/-{753,1416,1899,1965}; even: r=+/-708.
```

In each of these columns G is reducible exactly when 6 divides ell and
3 divides delta. In every other nonsplit seven-edge column G is
irreducible for every even ell and every integer delta. These are the
same ten columns in the frozen unshifted record, not new exclusions.

## 6. Actual factors and an all-length index bound

Suppose (1) holds, write q=a/2^j, and put d=ell/p and gamma=delta/p.
Let

```text
H0=A_gamma O_d+B_gamma E_d, M=N^(d/2).
```

The odd multiplication identity gives the exact polynomial factorization

```text
G=M^p*(P_p(H0/M)-P_p(q))=(H0-qM)*R(H0,M).               (15)
```

The rational expression displayed here is a polynomial after multiplying
by M^p. Its first factor is itself the lower direct form G_(d,gamma,q).
The factors are coprime: on H0=qM the second factor is
P_p'(q) M^(p-1), with P_p'(q)=p Q_p(q) nonzero. For this derivative
identity, differentiate eta=(t+sq)/2 along t^2+15q^2=4. Then
eta'=s*eta/t, so differentiating (12) and comparing its s coefficient
gives P_p'=p Q_p. M=H0=0 has no nonzero
projective solution: N=0 implies v=+/-su and exactly one of v+su,v-su
vanishes; the coefficient of the surviving power in H0 is a nonzero
multiple of lambda^(+/-gamma).

At a legal canonical index write J=p l. Formula (13) and the canonical
phase J>=2k+4 [odd] or J>=2k+3 [even] imply l>j. Set

```text
A0=U_l, H=2^(l-j), X=A0-aH, P_p(z)=sum b_t z^t.
```

Multiplying the polynomial difference by 2^(pl) gives integer factors

```text
C_n=epsilon*X*Y, epsilon=-1 [odd], +1 [even],
Y=sum over i=0..p-1 of c_i X^i H^(p-1-i),
c_i=sum over t=i+1..p of b_t*2^((p-t)j)*binom(t,i+1)*a^(t-i-1),
c_0=2^((p-1)j)*P_p'(q) !=0.                             (16)
```

The parity of C_n makes both integer factors nonzero. If |C_n|<=B,
with integer B>=1, then |X|,|Y|<=B. Put

```text
K0=max(abs(c_0),1+sum_(i=1)^(p-1) abs(c_i)).             (17)
```

For H<=B the bound abs(c_0)H<=K0 B is immediate. For H>B>=1,
each B^i H^(p-1-i) is at most B H^(p-2), and B<=B H^(p-2). Equation
(16) therefore gives the same bound after dividing by H^(p-2).
Thus every legal center on this progression satisfies

```text
abs(c_0)*2^(l-j)<=K0*B,
c_0^2*4^(l-j)<=K0^2*B^2.                               (18)
```

This is an explicit index bound at every suffix length. When an actual
support column is available, the frozen support endpoint construction
supplies B. No support expansion is needed for the theorem itself.

## 7. A quintic control beyond the universal cubic obstruction

At k=9 take q=1/8, p=5. Then

```text
w=P_5(1/8)=15905/32768,
r=31810 [odd], r=-15905 [even],
4-15q^2=241/64, Q_5(q)=1441/4096.
```

These are nonsplit columns. In particular G_(10,0,w) has an actual
quadratic factor 4uv-N/8 and a coprime factor of degree eight. More
generally any even ell divisible by ten and delta divisible by five
gives a factorization by (15). For J=5l, H=2^(l-3), X=U_l-H, formula
(16) becomes

```text
Y=7205H^4-12150XH^3-2550X^2H^2+1125X^3H+225X^4.          (19)
```

Here abs(c_0)=7205 and K0=16051, so an integer center requires

```text
7205*2^(l-3)<=16051*B.                                  (20)
```

The negative root gives the corresponding negative columns and the same
bound. This is an algebraic index bound, not a classified support fibre.
The universal modulo-three contradiction does not apply: r is not
divisible by three. No claim is made that other necessary conditions
permit a valid center. Neither the length-nine support frontier nor any
prime, modulus, divisor, or trajectory scan is enlarged here.

## 8. Verification and preservation

The producer saves rational-root data, exact composed direct factors,
odd-root field powers, the binary lift, integer factor controls, and
the symbolic bound coefficients. The independent validator reconstructs
P_p and Q_p by binomial expansion, reconstructs direct forms separately,
checks field powers in four coordinates, and replays C_n from the original
canonical cubic recurrence. Finite controls audit implementation; the
proof above provides every unrestricted quantifier.

```sh
python3 scripts/certify_suffix_even_factors.py
python3 scripts/validate_suffix_even_factors.py
```

The frozen checkpoint is `results/inverse_checkpoint_verification.json`,
SHA-256 `6dc3a139318a1b4435ace383c72c31e5fd853de2331c6a9cb2e06b928c7bc33c`.
All 968 non-overview bindings are preserved. Only new files are added.

