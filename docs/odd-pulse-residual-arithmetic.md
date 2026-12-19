# A complete bounded-order classification and a mixed-prime extinction family

## Results and scope

The residual odd-root problem can be bounded by orbit order without putting
an upper bound on the modulus. In the qualifying stationary-positive,
two-critical, valuation-two setting, every odd-root reference with

    L=ord_N(-2)<=8004

has one of exactly nine moduli:

    6661, 8389, 9829, 11701, 20101, 23269,
    57781, 82021, 484069.

All nine have complete incoming-superset first-pulse extinction before
`J-1`, where `P=L/2` and `J=P-2`. The extinction certificates below use
the existing exact four-column theorem and the elapsed-time memory bound;
they do not replay a raw frontier. In particular, every qualifying odd-root
reference has `L>=1284`, and equality occurs only at `N=57781`.

A second result closes an infinite family with two independently varying
prime exponents:

    N=109^a*4441^b,  a,b>=1,  a+2b=3 modulo four.       (1)

Every member is qualifying with odd relative root parity and has the same
complete extinction conclusion. This combines elementary prime-power and
CRT arguments, the frozen uniform cutoff `N>=2^44`, and two small-window
certificates. The second exceptional modulus is about `9.5*10^12`, but
its certificate needs only the modular coordinate at relative phase 42.

These are statements about the necessary retained-width auxiliary
`L`-pair inverse-prefix relation. They imply its inherited third normalized
reset and fourth avoiding-chain exclusion. They do not establish ordinary
Lychrel existence, unrestricted auxiliary termination, or reachability
exclusion for every earlier root window. The finite-order classification
is exhaustive only for `L<=8004`; it is not an exhaustive scan of
`N<2^44`.

## 1. Exact arithmetic qualification and signed gcds

The frozen modular classification and
[local phase arithmetic](odd-pulse-local-phase-arithmetic.md) give

    N=5 modulo sixteen, gcd(N,30)=1,
    g=-2, L=4h with h odd, g^(2h)=-1,
    r=3/5 in K=<4>, 5 outside H=<g>.                  (2)

Conversely these arithmetic conditions construct the intended positive
stationary root orbit with two critical sites and odd relative signed-root
visits. To recall the connection, the root coordinate is `5/2`, and
critical A and D have coordinates `-3/4` and `3/4`. If `g^e=r` with
e even, the first critical coordinate is `g^(e-1)` times the root.
The half-period multiplier is -1, supplying its opposite and hence both
critical sites. Positivity is exactly exclusion of 5 from the signed
powers of two. Since -1 belongs to H, these signed powers form H.
Finally `N=5 modulo sixteen` is exactly `v2(b_base+5)=2`, where
`b_base=(N-7)/2`; the exponent b in (1) is a separate variable.

Write `e=2j`. Since `4^h=-1`, the common sign is

    r^h=(-1)^j=sigma, sigma in {+1,-1}.

It follows that every modulus with this exact h divides one of the two
explicit positive integers

    G_(h,sigma)=gcd(4^h+1, 3^h-sigma*5^h).             (3)

The two signs cannot mix within one modulus. In fact
`gcd(G_(h,+1),G_(h,-1))=1`: a common odd prime would divide both
`2*3^h` and `2*5^h`. Also each G is coprime to 30, directly from its
two defining terms. These observations apply to all odd positive h.

Equation (3) is a complete finite *candidate generator* at bounded h.
It is not sufficient for (2); the full logarithm and positivity checks
below remain necessary.

## 2. Exhaustive enumeration at bounded order

For each odd integer `1<=h<=2001` and each sign, the companion performs
the following exact operations.

1. Compute (3) with integer exponentiation and Euclid's algorithm.
2. Factor G completely by trial division, and enumerate every positive
   divisor N. The factorization is also checked by multiplying its prime
   powers; primality is certified by trial division through the square root.
3. Retain `N>9`, `N=5 modulo sixteen`, and exact order `ord_N(g)=4h`.
   Since G divides `4^h+1`, the power `g^(4h)=1` already holds. Exact
   order is equivalent to `g^(4h/q)!=1` for every prime q dividing 4h.
4. Enumerate the cyclic subgroup of that known exact order, retaining
   precisely those moduli with an even logarithm of `3/5` and with 5
   absent from the subgroup.

Every qualifying N with `L<=8004` enters this list by (3), regardless of
its size. Conversely every retained row satisfies all of (2). No
probabilistic primality test, numerical logarithm, general-purpose
factorization library, or modulus ceiling enters the final verifier.

The exact successive counts are:

| Stage | Count |
| --- | ---: |
| Signed gcd calculations | 2002 |
| Nontrivial gcds | 527 |
| Divisor incidences, including 1 | 1680 |
| Modulus-congruence candidates | 335 |
| Exact-order candidates | 101 |
| Even root logarithm | 60 |
| Positive stationary candidates | 9 |

The gcd factorizations involve 184 distinct primes, the largest 186601.
The largest gcd is `5130276931043449`, at `(h,sigma)=(1215,+1)`.
These bounds describe the actual certificate and are not assumptions in
the factoring algorithm. The report stores every nontrivial gcd and its
complete factorization, every congruence candidate and its disposition,
and all nine accepted arithmetic records.

| N | L | e with (-2)^e=3/5 | h=L/4 | sigma |
| ---: | ---: | ---: | ---: | ---: |
| 6661 | 2220 | 1560 | 555 | +1 |
| 8389 | 2796 | 790 | 699 | -1 |
| 9829 | 1404 | 322 | 351 | -1 |
| 11701 | 2340 | 1606 | 585 | -1 |
| 20101 | 6700 | 6672 | 1675 | +1 |
| 23269 | 7756 | 6544 | 1939 | +1 |
| 57781 | 1284 | 44 | 321 | +1 |
| 82021 | 5468 | 2470 | 1367 | -1 |
| 484069 | 6660 | 3808 | 1665 | +1 |

The minimum-order assertion follows from this complete bounded-order
classification: a smaller qualifying L would also lie in its range.
The modulus 484069 factors as `109*4441`; the other eight are prime.

## 3. Short exact extinction certificates for all nine rows

At an even relative phase `t=2+2j`, the reference coordinate and the
all-history incoming-memory budget are

    w_t=-3*4^j modulo N,
    S=F(t)=2t-3+4 floor((t-2)/3).                     (4)

The bound on S includes every earlier ordinary and exceptional boundary
history. The [four-column theorem](odd-pulse-short-memory-fatal-words.md)
requires `N>=36S+105`. In modular coordinates its C and A intervals are

    C=[(7N+4S+41)/64, (23N-4S+1)/128],
    A=[(39N+4S+9)/64, (87N-4S-63)/128],             (5)

together with their antipodes `-C` and `-A` modulo N. These are real
endpoint inequalities on the integer w; they are exactly the required
ceil/floor conditions. Membership and `t<=P-8` guarantee complete
extinction at or before `t+4<=J-1`.

The following are sufficient certificates, not claims of the first empty
raw frontier. The companion checks every endpoint using integer arithmetic
after multiplication by 128.

| N | t | S | w_t | Interval | Extinction by |
| ---: | ---: | ---: | ---: | :---: | ---: |
| 6661 | 10 | 25 | 5893 | -C | 14 |
| 8389 | 12 | 33 | 5317 | A | 16 |
| 9829 | 30 | 93 | 3260 | -A | 34 |
| 11701 | 22 | 65 | 1841 | C | 26 |
| 20101 | 12 | 33 | 17029 | -C | 16 |
| 23269 | 12 | 33 | 20197 | -C | 16 |
| 57781 | 16 | 45 | 8629 | C | 20 |
| 82021 | 14 | 41 | 69733 | -C | 18 |
| 484069 | 20 | 61 | 181706 | -A | 24 |

Only nine selected coordinates are needed. No finite orbit equidistribution
assumption is being made, and no historical raw pulse suite is rerun.

## 4. A two-parameter prime-power family

Primality and the complete local arithmetic certificates are

| p | d_p=ord_p(-2) | Local logarithm of 3/5 | ((-2)^d_p-1)/p modulo p |
| ---: | ---: | ---: | ---: |
| 109 | 36 | 28 | 95 |
| 4441 | 2220 | 1588 | 2694 |

Both lifting coefficients are nonzero. The binomial lifting argument in
the frozen [prime-power construction](odd-prime-power-families.md) gives

    ord_(109^a)(g)=36*109^(a-1),
    ord_(4441^b)(g)=2220*4441^(b-1).                  (6)

It also shows that the local generated subgroups contain the complete
principal-unit kernels. Consequently the local root logarithms lift and
remain respectively 28 modulo 36 and 1588 modulo 2220.

The two orders in (6) have gcd exactly 12 for every positive a,b.
Indeed neither 109 nor 4441 divides the other prime's base order,
and their lifted factors have disjoint support. Both root logarithms
are 4 modulo 12. The generalized CRT therefore combines them into a
global exponent e; it is even because each local exponent is zero
modulo four. This establishes `3/5 in <4>` for every a,b, retaining
the complete common phase, not merely its sign.

Reduction modulo 109 excludes 5 from H: enumeration of its 36 powers
does not contain 5. This exclusion persists for every N in the family.
The global order is exactly

    L=6660*109^(a-1)*4441^(b-1).                     (7)

Each local half-order power is -1, and `L/d_local` is odd. Hence
`g^(L/2)=-1` simultaneously at both prime powers. The root orbit is
positive and has the two critical sites described in Section 1.

Finally `109=13 modulo sixteen` and `4441=9 modulo sixteen` give

    N=5 modulo sixteen iff a+2b=3 modulo four.        (8)

Thus (1) is precisely the valuation-two subfamily, with odd relative
root parity throughout. No assertion is made that an arbitrary pair
of individually qualifying primes has this CRT compatibility.

## 5. Every member of the mixed-prime family is extinct

The frozen [balanced-cover theorem](odd-pulse-balanced-orbit-cover.md)
handles every qualifying N at least `2^44`. The members of (1) below
that cutoff are exactly

    (a,b)=(1,1), (1,3).

Here is a finite symbolic exhaustion of exponent pairs. If b is odd,
(8) requires `a=1 modulo four`. Once `a>=5`,

    109^5*4441=68330289837109>2^44.

For a=1, the next odd exponent after b=3 is b=5, and
`109*4441^5>2^44`. If b is even, (8) requires `a=3 modulo four`, and
already

    109^3*4441^2=25541184846949>2^44.

Monotonicity in positive exponents covers all remaining pairs.
The first exceptional pair is the last row of Section 3. For the second,
the exact certificate is

    N=9547041655189, L=131351723460,
    t=42, S=133, w_t=6248506771861 in A.              (9)

The same integer checks of (4)-(5) verify its memory, local-size,
interval, and usable-endpoint conditions. Thus it is extinct by phase
46, without enumerating its enormous period or its raw state graph.
Together with the cutoff theorem, this proves the whole family.

## 6. A failed shortcut: a common sign is not a complete logarithm

One cannot skip the subgroup check in Section 2. A concrete counterexample
to that shortcut is

    N=3597109=61*109*541, h=135, L=540, sigma=+1.

It has `N=5 modulo sixteen`, exact order L, `g^(L/2)=-1`, and 5
outside H. It divides `G_(135,+1)`, so `(3/5)^135=1` globally.
The three local root logarithms are

    e=44 modulo 60, e=28 modulo 36, e=148 modulo 540.

All are zero modulo four, so even the synchronized fourth-root signature
passes. But the first two require respectively 8 and 4 modulo their
common divisor 12. No global e exists. Each prime separately contains
the ratio, yet their product does not. This identifies a genuine odd-part
CRT obstruction that remains after all the sign filters.

The bounded-order classification does not bound the growth of the signed
gcd for unbounded h. Its largest computed gcd is not an asymptotic
estimate. Extending the order range is possible with the same exact
method, but this package does not infer completeness for any larger
range or replace the unresolved general residual problem with a scan.

## 7. Reproduction and preservation

```sh
python3 -B scripts/odd-pulse-residual-arithmetic-controls.py
```

The final verifier uses standard Python only. Discovery briefly used
SymPy to factor the bounded gcd list; the archived computation instead
reconstructs every gcd and factorization by elementary arithmetic and
checks the subgroup decisions directly. The theorem's completeness
argument is Sections 1-2, with the saved finite arithmetic as its explicitly
bounded computer-assisted component.

The frozen predecessor is `results/balanced_pulse_checkpoint_verification.json`,
SHA256 `4ebf9a1dc4286607ffb21bc8c1eacbcb0926771698e9bfb8684ac1d12c8f9b18`.
No inherited file is edited. The new report binds its proof, its own
verifier, the predecessor checkpoint, and the imported local and uniform
theorems. Historical scans, tests, and raw frontiers are not rerun.
