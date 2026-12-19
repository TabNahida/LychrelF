# Two critical sites at every dyadic valuation

## 1. Statement and dynamics

For every integer k>=1 define

    N_k = 1781^k = 13^k * 137^k,
    b_k = (N_k-7)/2,
    L_k = 204 * 1781^(k-1).                              (1)

Every b_k is an odd stationary-positive base for the retained-width
auxiliary map

    v = c + R_n(c),
    Q_b(c,n) = (v + R_n(v) + 1, n+1),  provided v < b^n.  (2)

Here 0<=c<b^n, and R_n reverses exactly n digits, including leading
zeros. The stationary root word S has exactly L_k radial pairs and
exactly two critical sites. A radial symbol is the sum of the two
digits at equal distances from the outside.

For **every prescribed integer nu>=1**, infinitely many k in an
explicit residue class give v2(b_k+5)=nu. Consequently these bases have
exactly (nu+1)^2 classified intermediate words in two-map chains into S.
Every one has an actual finite-center realization, by the imported
[interval-center theorem](odd-interval-centers.md). The count is thus
unbounded in a family with two critical sites, in addition to the
previous single-critical family.

This is a result about stationary structure and specified finite
two-map realizations. It supplies no uniform bound on arbitrary first
entry, no third inverse-row reset, no infinite trajectory from a finite
center, and no ordinary reverse-and-add Lychrel seed. Ordinary reversal
uses canonical digits and does not include the extra addition of one
in (2).

## 2. Imported facts and why 1781 is useful

The [stationary-ray classification](auxiliary-stationary-rays.md)
provides the following facts for odd b, with N=2b+7.

* A positive stationary root orbit exists exactly when 5 is absent
  from the signed powers of two modulo N.
* The stationary coordinate evolves by w -> -2w modulo N, starting
  at w_0=(N+5)/2, or 5/2 modulo N.
* With b=2m+1, the only critical states are A(k=m) and D(k=m).
  Their coordinates satisfy 4w_A=-3 and 4w_D=3 modulo N.
* Distinct ordinary states have distinct coordinates. Thus a unit
  root has orbit length equal to the multiplicative order of -2.

These statements include digit legality; a modular orbit is not being
substituted for a carry path without that theorem.

The first member, b=887, already appears in the frozen two-critical
controls. Its modulus factors as 1781=13*137. The factor 137 prevents
the trap value 5, while both factors admit the critical ratio 3/5.
Their local logarithms agree modulo the common factor of their orders.
The factor 13 also changes the product's residue modulo eight: powers
of 137 alone are always one modulo eight and would give only nu=1.
The product 1781 is five modulo eight and generates all units that are
one modulo four at every power-of-two modulus. This explains the
choice of the family rather than treating the successful base as an
unexplained numerical coincidence.

## 3. Positivity for the whole family

Direct modular exponentiation gives

    2^68 = 1 mod 137,
    (-1)^68 = 1 mod 137,
    5^68 = -1 mod 137.                                  (3)

Every signed power of two has 68th power one modulo 137, so none equals
5 there. If 5 were a signed power of two modulo N_k, reduction modulo
137 would contradict (3). This proves stationary positivity for every
k, without computing an orbit or assuming that positivity lifts in
the other direction. Since 1781=1 modulo four, (1) gives an odd integer
base, and its smallest value is 887.

## 4. Orders at the two prime powers

The required small computations are

| Prime p | ord_p(-2) | (-2)^ord modulo p^2 | Logarithm of 3/5 modulo p |
| --- | ---: | ---: | ---: |
| 13 | 12 | 40 = 1+3*13 | 1 |
| 137 | 68 | 13016 = 1+95*137 | 13 |

The primes can be checked by trial division up to their square roots.
For the order checks, the full order exponent gives one, while dividing
12 by either prime factor 2 or 3 does not; dividing 68 by 2 or 17 does
not. The last column means (-2)^1=3/5 modulo 13 and (-2)^13=3/5 modulo
137. All denominators in this note are modular inverses of units.

For completeness, the lifting argument is elementary. If p is odd,
t=ord_p(g), and g^t=1+pc with p not dividing c, then binomial expansion
shows

    v_p((g^t)^(p^h)-1) = h+1.                            (4)

Indeed, if u=1+p^s d with p not dividing d and s>=1, the first
nonconstant term of u^p is p^(s+1)d. Every subsequent term is divisible
by p^(s+2). For an exponent relatively prime to p, the same expansion
leaves valuation s. Any exponent giving one modulo p^k must first be
a multiple of t, and then must contain p^(k-1). Conversely that
exponent suffices by (4). Applying this to the table proves

    o_13(k)  = 12 * 13^(k-1),
    o_137(k) = 68 * 137^(k-1).                           (5)

The gcd of these two orders is exactly four. The Chinese remainder
theorem therefore gives

    ord_(N_k)(-2) = lcm(o_13,o_137) = L_k.                (6)

The root 5/2 is a unit modulo N_k, so its period is exactly L_k.
The theorem is about the root carry word; a shorter period of an
unlabelled symbol projection is not used or needed here.

## 5. Both critical coordinates occur

The subgroup generated by g=-2 modulo p^k contains every principal
unit, meaning every residue congruent to one modulo p. To see this,
the subgroup generated by g^t has order p^(k-1) by (5), consists of
principal units, and that is the total number of principal units.

The ratio 3/5 is already a power of g modulo each prime by the table.
Its quotient by that power is a principal unit at each higher level.
Hence it remains a power of g modulo p^k. Write the resulting unique
exponents modulo the local orders as e_13 and e_137. Reduction gives

    e_13 = 1 mod 12,     e_137 = 13 mod 68.               (7)

Both are one modulo four. Since the common divisor of the orders is
four, generalized CRT supplies a unique e modulo L_k satisfying

    g^e = 3/5 mod N_k.                                  (8)

Now 4w_0=10. At i_A=e-1 modulo L_k,

    4g^(e-1)w_0 = 10*(3/5)*(-1/2) = -3 mod N_k.         (9)

Thus A occurs. Each local order in (5) has 2-adic valuation two. In
the group of units modulo an odd prime power the only square roots
of one are +/-1: from (x-1)(x+1)=0, their gcd divides two, so one
factor must contain the full prime power. Therefore g^(o_p/2)=-1.
The quotients L_k/o_p are odd, and consequently

    g^(L_k/2) = -1 mod N_k.                             (10)

This sends w_A to w_D. Both sites occur, and the imported classification
permits no others. Their exact labelled phases are

    i_A = (e-1) mod L_k,
    i_D = (i_A+L_k/2) mod L_k.                           (11)

They are distinct, since 3 is a unit and N_k>6. The same arithmetic
also gives

    i_A = 0 mod 4,   i_D = 2 mod 4,
    L_k/2 = 2 mod 4.                                   (12)

The site occurring first need not be A. In particular, ordering sites
by phase must be done after computing (11), not by their labels.

## 6. Selecting every dyadic valuation

Put a=1781=1+4*445. For every positive integer n,

    v2(a^n-1) = 2+v2(n).                               (13)

For odd n, expansion or the geometric sum gives valuation two. On
successive squaring, a^n remains one modulo four, so a^n+1 has
valuation one; each squaring adds exactly one to the valuation of
a^n-1. This proves (13) without invoking an unproved lifting rule.

For every M>=2, a has order 2^(M-2) modulo 2^M. Its powers are all
congruent to one modulo four, and there are exactly 2^(M-2) such units.
Thus they exhaust this subgroup. In particular there is a unique

    t_nu mod 2^(nu-1) with a^t_nu = -3 mod 2^(nu+1).    (14)

This includes nu=1, where the modulus for the exponent is one and
t_1=0. The two lifts of that exponent modulo 2^nu are
t_nu and t_nu+2^(nu-1). Exactly one gives -3 modulo 2^(nu+2).
Choose the other and call it a_nu. It satisfies

    a^a_nu+3 = 2^(nu+1) mod 2^(nu+2).                  (15)

For all positive k=a_nu modulo 2^nu, (15) is unchanged, since the
order of a modulo 2^(nu+2) is 2^nu. Therefore

    v2(b_k+5) = v2((a^k+3)/2) = nu.                    (16)

Conversely, (16) forces this same residue class. This also proves
infinitude: each class contains infinitely many positive k, and b_k
strictly increases with k. The first classes are k=0 modulo two for
nu=1, k=1 modulo four for nu=2, and k=3 modulo eight for nu=3.
The zero exponent itself is excluded from (1); in the nu=1 class the
first admissible exponent is two.

Only powers modulo small powers of two are needed to find a_nu.
Constructing the integer 1781^a_nu is unnecessary even when a_nu is
enormous. Finite controls through nu=64 and at 128 and 256 exercise
this distinction. They are checks of the algorithm; the all-nu
statement follows from (13)-(16).

## 7. Consequences for actual finite centers

The [interval theorem](odd-interval-pulses.md) classifies intermediates
P in complete necessary chains W -> P -> S. At each of the two
critical sites choose a length ell in {0,...,nu}. The two supports
are disjoint, all selections occur, and the resulting words are
distinct. Equations (1)-(16) verify its hypotheses for every family
member. This yields exactly (nu+1)^2 intermediates.

The [finite-center theorem](odd-interval-centers.md) then proves an
actual Q trajectory C -> Y -> Z realizing each selected P at time
one and S at time two. Its minimum initial retained width is

    2L_k + (m*(ell_A+ell_D) mod 2),    m=(b_k-1)/2.      (17)

Every selection also has a realization at width 2L_k+1. Every
nonstationary selection first reaches S at time exactly two. These
are imported conclusions about finite centers, stronger than the
existence of a necessary carry prefix, but still involving only two
maps.

For nu=1, k is even, b=1 modulo four, and m is even. All four
selections have minimum width 2L_k. For nu>=2, k is odd, b=3 modulo
four, and m is odd. Put E=floor(nu/2)+1 and O=ceil(nu/2), the counts
of even and odd lengths in 0,...,nu. Exactly E^2+O^2 selections have
minimum width 2L_k, and 2EO have minimum width 2L_k+1. In particular,
the nu=2 subfamily k=1 modulo four has nine selections, with minimum
width counts five and four.

For that subfamily, the frozen [two-critical reset theorem](odd-two-critical-reset.md)
also applies. It leaves only the second-site length-one selection in
a possible fourth avoiding chain. The present arithmetic family
does not remove that remaining case. Its critical phase congruences
do not establish a new reset or a bound on arbitrary entry delay.

## 8. Reproduction, controls, and evidence boundary

The producer lifts the logarithms without enumerating a root word.
At level h, write q=p^h, M=pq, o=t*p^(h-1), and assume g^e=3/5 modulo q.
Compute

    c = (g^o mod M - 1)/q,
    u = (3*5^(-1)*g^(-e)) mod M,
    delta = ((u-1)/q)*c^(-1) mod p,
    e_new = e+delta*o.                                 (18)

Here c is nonzero modulo p by (4). Since
(1+qc)^delta=1+delta*q*c modulo M, (18) is the unique lift.
To combine the two local exponents use

    e = e_13 + o_13 * [((e_137-e_13)/4)
                       * inverse(o_13/4 mod o_137/4)] mod L_k. (19)

An independent checker does not import this producer arithmetic.
It tries every one of the p possible lifts at each level, proves
uniqueness by counting the successes, checks exact orders using
their complete prime factorizations, and tests (8)-(12) directly.
For each dyadic control it checks the distinguishing congruence (15),
the minimal exponent range, and the stated period; it never constructs
1781 to an exponent specified by a high-valuation residue class.

The controls use k=1,...,16,25,32,64. Only the first member's length-204
root is checked by a literal stationary walk. Large members are
arithmetic controls, not materialized words or trajectories. Base 887's
nine actual finite-center realizations are also present in the frozen
interval-center certificate; the present proof imports that theorem
instead of claiming new enormous explicit digit trajectories.

The package binds the spatial-reset checkpoint and preserves all
3650 of its non-overview bindings. The older standalone paper and
all earlier proof documents remain unchanged. Commands:

```sh
python3 -B scripts/certify_odd_prime_power_families.py
python3 -B scripts/validate_odd_prime_power_families.py
python3 -B -m unittest tests.test_odd_prime_power_families -v
```

No novelty claim is made. The mathematical contribution of this
checkpoint is the proved infinite two-critical family with selectable
valuation and the resulting application of the existing center theorem.
