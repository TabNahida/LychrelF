# Odd-order divisors exclude threshold-family critical pairs

## The previously unresolved exponent 77

The historical [bounded threshold scout](../results/odd_pulse_threshold_scout_archive/README.md)
left n=77 unresolved because its bounded primality-certificate search for a
large factor stopped. That historical record remains unchanged. A much
shorter certificate now excludes this member from the intended positive
two-critical root class, without certifying the large factor at all.

For the local endpoint family put

    b_n=3*2^(2n-1)-8n+7,
    N_n=2b_n+7=3*4^n-16n+21,  n>=3.

At n=77 the exact factorization identity is

    N_77=68507889249886074290797726533575766546371836741
        =1619*42314940858484295423593407370954766242354439.

The decisive computations are only

    (-2)^809 = 1 modulo 1619,
    (-1)^809 = -1 modulo 1619.

If some power of -2 were -1 modulo N_77, reduction modulo 1619 and
raising to the odd power 809 would give 1=-1 modulo 1619. This is
impossible. Thus -1 is absent from H=<-2> modulo N_77. A single orbit
cannot contain both opposite critical coordinates: their ratio is -1.
Here 3 is a unit modulo N_77, as verified directly, so the ratio argument
is legitimate. The n=77 member is therefore nonqualifying for the target
two-critical theorem. No claim about its full root positivity or exact
critical count is needed.

This conclusion does not depend on primality of either displayed factor,
the exact order of -2, or any discrete logarithm. An odd annihilating
exponent suffices. The earlier lack of a primality witness was a limit
of that producer, not evidence that the mathematical case was difficult.

## A general local exclusion certificate

Let D>2 be odd and let e>0 be odd. Suppose

    D divides N,  (-2)^e=1 modulo D.

Then -1 is absent from <-2> modulo N. The proof is the same power
comparison. It uses only the displayed modular equality, not primality
of D or minimality of e. When the critical coordinates are units, it
excludes two opposite critical sites in any one stationary orbit.

If N has a nonunit critical coordinate, the ratio step must not be used
without checking that coordinate. For the threshold family a separate
gcd invariant handles this case: multiplication by -2 preserves gcd with
odd N. The root numerator is 5 and the critical numerator is 3, up to
unit power-of-two denominators. Consequently a critical point can belong
to the actual root orbit only if gcd(N,3)=gcd(N,5)=1. Indeed the two gcds
belong to {1,3} and {1,5}, respectively, and can be equal only at 1.

Thus for threshold members with 1619 dividing N_n there are two cases.
If gcd(N_n,15)>1, the gcd invariant excludes actual root membership of
either critical point. Otherwise the odd-order certificate excludes the
opposite critical pair. Every such member fails the target q2 condition.

## An explicit infinite collection of excluded exponents

Take D=1619 and e=809. Since (-2)^e=1, also 4^e=1 modulo D.
The expression N_n=3*4^n-16n+21 is periodic modulo D with period

    M=D*e=1309771.

In particular every exponent

    n=77+1309771*k,  k>=0,

has D dividing N_n and is nonqualifying. The power identity and linear
term both retain their residues when n is increased by M.

There is an exact description of all classes modulo this displayed
period. Since gcd(D,e)=1 and 16 is invertible modulo D, for each
r in {0,...,e-1} define

    a_r=(3*4^r+21)*16^(-1) modulo D,
    n_r=r+e*((a_r-r)*e^(-1) modulo D).

Then 0<=n_r<M, n_r=r modulo e, and n_r=a_r modulo D. Therefore
D divides N_(n_r). Conversely, if D divides N_n, let r=n modulo e;
the equation forces n=a_r modulo D, hence n=n_r modulo M by CRT.
The e classes are distinct because their residues modulo e differ.

Exactly 809 of the 1,309,771 exponent classes modulo M are excluded by
this divisor alone: their density among exponent classes is 1/1619.
This is not an estimate for the density of qualifying bases. Other
divisors and the actual-root subgroup condition impose further restrictions.
The representation may use a nonminimal period; no minimal-period claim
is required for either the exact class count or the density.

## Elementary gcd exclusions and limits

The same threshold expression gives

    3 divides N_n iff n=0 modulo 3,
    5 divides N_n iff n=3 or 4 modulo 10.

For the first equivalence reduce -16n+21 modulo 3. For the second use
4^n=(-1)^n modulo 5, separating odd and even n. By the gcd invariant
these are additional nonqualifying classes. Their union occupies 14
classes modulo 30, leaving 16 classes in which subgroup conditions
still have to be checked. None of these necessary arithmetic conditions
alone proves uniform absence of qualifying endpoint-family members.

The new certificate resolves n=77 specifically and supplies an infinite
arithmetic exclusion. It does not extend the original producer-only
classification of its other 31 records into an independent replay, prove
the uniform pulse extinction conjecture, or construct an ordinary
reverse-and-add Lychrel number. The central remaining proof problem is
still the seed-dependent occupancy at the mandatory signed-root visit.

## Reproduction

The companion script checks the n=77 identity, the odd power, all 809
CRT residues, uniqueness, and the complete 30-class gcd pattern. These
are checks of the finite certificate supporting the written unbounded
argument, without primality tests or factoring commands.

```sh
python3 -B scripts/certify_odd_threshold_odd_order_obstruction.py
```

Its report preserves the historical unresolved record as provenance and
states the new, narrower conclusion explicitly. A resolved exclusion of
q2 does not claim a completed primality certificate for the large factor.
