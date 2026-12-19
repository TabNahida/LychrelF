# Local phase compatibility for odd-root pulse arithmetic

## Results and scope

This note strengthens the arithmetic restrictions on a qualifying
stationary-positive, two-critical, valuation-two odd-base reference.
Write

    N=4m+9=2b+7, g=-2, L=ord_N(g), P=L/2,
    H=<g>, K=<4>, r=3/5 modulo N.

The inherited hypotheses give N=5 modulo 16, gcd(N,15)=1,
g^P=-1, L=4 modulo eight, r in H, and 5 outside H. The signed-root
visit parity is measured relative to critical A, complementing the
first critical site if necessary. The principal new conclusions are:

* A Jacobi symbol determines that parity without computing a discrete
  logarithm. Odd-root moduli have residue 53,181,197,229 modulo 240;
  even-root moduli have residue 37,101,133,149 modulo 240.
* For each prime p dividing N, write p-1=2^a*q with q odd. The local
  fourth-root signature of r must select the same exponent modulo
  four at every prime. In the odd-root case r^q is a common sign,
  either +1 at every prime or -1 at every prime.
* Every odd-root modulus is free of the prime 137. More strongly,
  no qualifying critical root modulus can contain both 6661 and 8389,
  regardless of their exponents or other factors. Individual membership
  of r in each local orbit does not overcome this phase obstruction.
* Both common signs occur in infinite qualifying odd-root families.
  The new family N=8389^k, k=1 modulo four, has common sign -1.
  Its complete incoming-superset pulse is empty by J-1 for every
  positive qualifying exponent, by the inherited analytic theorem
  and the independently verified archived k=1 control.

The arithmetic restrictions are necessary filters and exact family
exclusions. They do not prove that every remaining short odd-root orbit
hits a fatal interval. The last family conclusion is an extinction
theorem with the inherited necessary fixed-prefix scope, not ordinary
reverse-and-add Lychrel existence or unrestricted auxiliary termination.

## 1. A factorization-free parity criterion

Choose e with g^e=r. The coordinate ratio between the Q root 5/2
and critical A at -3/4 shows that critical A has root-relative phase
e-1. The two signed roots differ by P, which is even. Consequently
the relative signed-root visit has parity

    t=1-e modulo two.                              (1)

Complementing the first site changes the root sign but not (1).
Because N=5 modulo eight, the standard Jacobi formulae give

    (-1/N)=1, (2/N)=-1, (g/N)=-1.

Multiplicativity and the fact that inversion preserves a unit's Jacobi
symbol imply

    (15/N)=(r/N)=(g/N)^e=(-1)^e.                   (2)

Thus the visit is odd if and only if (15/N)=+1. This is an equivalence
under the qualifying membership hypothesis r in H, not a sufficient
test for membership of an arbitrary modulus.

For N=1 modulo four and coprime to 15,

    (3/N)=+1 for N=1 modulo 12, -1 for N=5 modulo 12,
    (5/N)=(N/5).

Combining these formulae with N=5 modulo 16 gives the complete table:

| Relative signed-root parity | N modulo 240 | b modulo 120 |
| --- | --- | --- |
| odd | 53,181,197,229 | 23,87,95,111 |
| even | 37,101,133,149 | 15,47,63,71 |

The excluded residues have gcd(N,15)>1. These are all eight admissible
classes; the table does not assume primality or squarefreeness.
For example, the inherited even-root extinction theorem immediately
applies to every qualifying N>=2^28 in the second row. This translates
an otherwise orbit-defined hypothesis into a small modulus condition.

## 2. Local signatures retain more than the Jacobi symbol

Fix p dividing N and write p-1=2^a*q, q odd. The frozen local-order
theorem gives

    ord_p(g)=ord_p(2)=4u, u odd, u divides q.       (3)

Hence a>=2 and q/u is odd. Define

    G_p=g^q modulo p, R_p=r^q modulo p.

Equation (3) implies that G_p has order exactly four, with
G_p^2=-1. Reducing g^e=r modulo p gives

    R_p=G_p^e.                                    (4)

There are just four possible values on the right, and they are
distinct. Thus the pair (G_p,R_p) determines e modulo four without
searching the full local orbit. The value of e modulo four must agree
at every prime divisor of N. A mismatch proves r outside H globally,
even if each local modulus separately admits a logarithm of r.

In the odd-root case e=2j, so (4) becomes

    R_p=(-1)^j for every p dividing N.             (5)

In particular R_p must be +1 or -1 and the sign must be common.
The local parity condition R_p in {+1,-1} is equivalently

    r^(2q)=1 modulo p,
    r is a 2^(a-1)-st power in (Z/pZ)^*.           (6)

The second equivalence follows because this cyclic group has order
2^a*q: the image of the 2^(a-1)-power map is its unique subgroup
of order 2q. For a=2 this is quadratic residuosity; for a=3 it is
quartic residuosity; larger a require higher powers of two. A quadratic
test alone loses precisely this information when a>2.

Every odd-root prime factor consequently obeys (15/p)=+1 and

    p=1,17,49,53 modulo 60.                        (7)

These residue classes are necessary but weaker than (6). Local tests
at p apply to every exponent of that prime: any relation modulo p^h
reduces to the same relation modulo p. Conversely the kernel of
reduction from units modulo p^h to units modulo p has odd order, so
reduction loses no two-primary order. The odd parts of the local
orders and the compatibility of their full logarithms remain additional
requirements. Neither (5) nor (6) alone establishes global membership.

## 3. Two uniform obstructions missed by global Jacobi parity

### The factor 137 cannot occur in an odd-root modulus

For p=137, the inherited arithmetic gives ord_p(g)=68=4*17 and
g^13=r. Here a=3, q=17, and direct modular powers give

    G_137=37, R_137=37, 37^2=-1 modulo 137.

The local phase is e=1 modulo four, so every qualifying modulus
divisible by 137 has even relative root parity. In particular no
odd-root modulus contains 137, at any exponent. Yet (15/137)=+1;
the quadratic test alone does not detect this obstruction. This is
consistent with the inherited even-root family based on 13*137.

### Two individually legal odd-root primes have incompatible phases

The known prime 6661 has local critical logarithm e=1560=0 modulo four.
The prime 8389 has e=790=2 modulo four, as certified in Section 4.
Their odd cofactors and signatures are

    q_6661=1665, R_6661=+1,
    q_8389=2097, R_8389=-1.

Any global exponent e would have to be both zero and two modulo four.
Therefore every modulus divisible by 6661*8389 fails r in H. This
excludes all products 6661^a*8389^b with a,b>=1 and every multiple
of such a product, under the usual unit assumptions. In particular,
products with a+b=1 modulo four have the desired N=5 modulo 16 but
still fail critical root membership.

Both prime factors pass Jacobi parity, the stronger local odd-root
test (6), positivity, and individual critical membership. It is the
common-phase requirement in (5) that excludes their product. This is
a genuine CRT compatibility obstruction, rather than a missing local
prime condition or a numerical failure to find a logarithm.

## 4. A qualifying infinite family with the opposite common sign

Let p=8389. The finite arithmetic certificate is

    p is prime,
    2796=4*3*233,
    g^2796=1 modulo p,
    g^(2796/q)=8388,7697,4096 modulo p for q=2,3,233,
    g^2796=1+7849p modulo p^2,
    g^790=3/5 modulo p,
    5^2796=691 != 1 modulo p.                     (8)

Trial division through 91 verifies primality; the three nonidentity order
quotient residues certify ord_p(g)=2796. The nonzero lifting coefficient
gives

    ord_(p^k)(g)=2796*p^(k-1), k>=1.               (9)

For completeness, the binomial expansion of 1+7849p gives exact
p-adic valuation j+1 for its p^j-th power minus one. Thus the
order gains exactly one factor p at each lift. The subgroup generated
by g^2796 contains all principal units at modulus p^k, so the local
critical relation also lifts. Its exponent has the form

    e_k=790 modulo 2796, hence e_k=2 modulo four.  (10)

The exclusion of 5 in (8) persists under lifting. The order in (9)
has two-adic valuation two; its halfway power is the unique involution
-1 of the prime-power unit group. Thus the root is positive and has
exactly two critical sites. Since p=5 modulo 16, the valuation-two
subfamily is exactly

    N=8389^k, k positive and k=1 modulo four.      (11)

Every member has odd relative root parity and common sign -1 in (5).
The frozen 6661 family supplies infinitely many examples with common
sign +1. Consequently neither common sign is an obstruction to the
existence of qualifying odd-root references. The local signature
theorem restricts compatibility, not which of the two signs is allowed.

## 5. Extinction for the entire 8389 family

The [antipodal cutoff theorem](odd-pulse-antipodal-cutoff.md) proves
extinction by J-1 for every qualifying N>=2^44 with L>=N/1024,
including all earlier raw boundary histories. Equation (9) gives

    L/N=2796/8389>1/1024.

For every k>=5, p>2^13 implies N>2^65>2^44. Thus the analytic
theorem covers every qualifying exponent in (11) except k=1.

The remaining case is already an independently verified finite theorem
in the [frozen pulse certificate](../results/odd_pulse_memory_certificate.json.gz),
[validation report](../results/odd_pulse_memory_validation.json), and
[proof review](odd-pulse-memory-review.md). Its base-4191 record has

| Quantity | Value |
| --- | ---: |
| N; m; L; P | 8389; 2095; 2796; 1398 |
| First and second absolute critical phases | 789; 2187 |
| First site complemented | false |
| Absolute seed boundary | 791 |
| Absolute first empty boundary | 803 |
| Absolute target boundary i2-2 | 2185 |
| Relative extinction phase; relative J | 14; 1396 |

This was a complete incoming-superset calculation, not just a selected
root path. The archived independent validation establishes it, and no
new raw replay is needed. Since 14<J-1, it closes the last member of
(11). The frozen history reduction and local triple-reset theorem
then give the third normalized reset at i2-2 and exclude fourth
avoiding chains in the necessary L-pair inverse-prefix relation for
this whole family. No assertion is made about the reachability of
every earlier hypothetical local root window.

## 6. What the new constraints do not yet prove

The global parity table is exact only after critical membership has
been established. Applying it to an arbitrary positive odd modulus
would incorrectly turn a necessary character test into a root theorem.
The local signatures are stronger but still forget odd-order information.
For example 5^1665=1 modulo 6661, so 5 has trivial two-primary
signature there, while 5^2220=5312!=1 proves 5 outside H. The
positivity obstruction in this example lives in the odd quotient.

Let h=L/4, which is odd, and let sigma be the common sign in (5).
The same sign is r^h modulo N, since r=g^e with e even and
g^(2h)=-1. Therefore the exact necessary divisibility becomes

    N divides gcd(4^h+1, 3^h-sigma*5^h).          (12)

The sign in this gcd is now fixed by local phase. However no useful
uniform upper bound on this gcd follows merely from identifying that
sign. Both sign branches have actual infinite prime-power examples.
Equation (12) is retained as an arithmetic constraint, not claimed
as an orbit-length estimate.

Similarly, the existing signed-coset packing argument uses the two
multiplicatively independent rational generators 4 and 3/5. Replacing
3/5 by sigma*3/5, or passing to the odd-order subgroup <16>, does
not introduce a third independent generator: -1 is torsion. The
same direct packing method therefore remains a rank-two argument;
the phase synchronization by itself gives no logarithmic-cubed or
power-of-N order lower bound. This does not rule out a different
packing theorem, but avoids silently inferring one from the new sieve.

The remaining short-orbit problem needs a link between these compatible
arithmetic relations and the actual raw occupancy path or fatal-region
visits. The results here narrow that problem and close a second infinite
odd-root family, while keeping the unproved general implication explicit.

## 7. Reproduction and preservation

```sh
python3 -B scripts/validate_odd_pulse_local_phase_arithmetic.py
```

The new checker uses exact Jacobi arithmetic for the complete eight-class
table, fixed modular certificates for 137,6661,8389, and the archived
k=1 scalar boundaries. It checks the full four-phase CRT obstruction
and binds the inherited extinction theorem. There is no broad prime or
base scan, no large orbit enumeration, and no old raw replay or test run.
The unbounded statements are proved above rather than extrapolated from
these finite controls. All 2140 direct non-overview bindings and 2125
distinct paths of the conductor-pulse checkpoint are preserved.
