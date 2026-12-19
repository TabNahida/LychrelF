# Modular filters for the base-122 center-return problem

## 1. Exact domains and the return relation

The [period-four center derivation](compatible-higher-periods.md) gives
the broad autonomous map, with retained reversal and M=122^n,

    h=c+R_n(c)+1-M,
    Fhat(c,n)=(113M-1-h-R_n(h),n+1),    0<=h<M.       (1)

Its narrow restriction F also requires h+R_n(h)>=M. The arguments below
apply to both maps. All stated returns require every actual intermediate
domain in (1); solving the congruences alone does not construct a return.

Use the stationary radial padding word

    S=(199,109,129,116,43,133,113,126).

Here radial(C) includes every opposite digit sum and, at odd retained
width, the actual middle digit. The middle digit must not be dropped
when reading either of the congruences below.

A positive k-block return edge C -> D means

    radial(Fhat^(16k)(C))=S^k radial(D).              (2)

The retained widths of C and D agree. The residual center D need not be
C. A cycle can have different positive block counts on its edges; let K
be their sum. Conditional padding makes any actual such cycle sufficient
for an infinite center orbit, but no such cycle is supplied here.

## 2. Every return edge has an affine residue law modulo 121

Because 122=1 modulo 121, reversal preserves the residue of every
retained-width number and M=1. Equation (1) gives

    h=2c,    h+R_n(h)=4c,
    Fhat(c)=112-4c=95-4(c-95)               (mod 121). (3)

The choice 95 satisfies 5*95=112 modulo 121. Iterating (3) for 16k
maps removes the negative sign. Moreover

    sum(S)=968=8*121.

Prefixing a radial block adds its pair sums modulo 121, independently
of their digit splits. Thus removing S^k does not change the residue,
and every edge (2) satisfies

    d-95=4^(16k)*(c-95)                    (mod 121). (4)

Composition around any return cycle therefore gives

    (4^(16K)-1)*(c-95)=0                   (mod 121). (5)

This also holds when K is the sum of different edge block counts.

## 3. Three exact cases for the total block count

The order of 4 modulo 11 is five: its residues through exponent five
are 4,5,9,3,1. Also

    4^5=1+5*11                            (mod 121).

Consequently 4 has order 55 modulo 121. More precisely, if 5 divides
K, write K=5m. The binomial theorem gives

    4^(16K)=(1+5*11)^(16m)=1+11*80m        (mod 121).

These identities determine the coefficient in (5) exactly:

| Total block count K | Necessary residue at every cycle vertex |
| --- | --- |
| 5 does not divide K | c=95 modulo 121 |
| 5 divides K but 55 does not | c=7 modulo 11 |
| 55 divides K | No restriction from this modulus |

In the first row, 4^(16K)-1 is a unit modulo 121. In the second it
is divisible by 11 but not 121, so (5) requires c-95 to be divisible
by 11. In the third the coefficient vanishes. Equation (4) transports
the corresponding restriction to every vertex of the cycle.

A one-block self-return must therefore have c=95 modulo 121, whereas
cycles with five or 55 total blocks can evade progressively stronger
parts of that filter. None of these residue conditions is sufficient.

## 4. Odd retained widths also have a modulo-123 restriction

Here 122=-1 modulo 123, so M=(-1)^n and
R_n(c)=(-1)^(n-1)c. Substituting in (1) gives

    n even: h=0,       h+R_n(h)=0,       Fhat(c)=112;
    n odd:  h=2c+2,    h+R_n(h)=4c+4,    Fhat(c)=5-4c
                                                     (mod 123). (6)

The empty retained word also satisfies the even case directly.
Widths increase by one at each map. After any positive even number
of maps, the output is therefore 112 for initially odd width, and 49
for initially even width, modulo 123.

Only at odd width are the signs of opposite positions equal, making
the residue determined by the radial word. The alternating sum of S
is zero, and its eight pairs shift the center by an even number of
places. Removing any number of blocks in (2) preserves that residue.
Every odd-width return target consequently satisfies

    d=112                                  (mod 123). (7)

Every center on an odd-width cycle satisfies (7). We do not transfer
the even-width literal residue 49 to radial centers: opposite digit
differences, omitted by the radial description, affect that residue.

The Chinese remainder theorem combines (5) and (7). At odd width,
the first two rows of the table respectively require

    c=6508  modulo 14883,    if 5 does not divide K;
    c=1096  modulo 1353,     if 5 divides K but 55 does not.

These are concrete filters for the finite-center search, with no
restriction on center width or on the positive individual block counts.

## 5. Arithmetic controls and reproduction

An independent mathematical review checked the affine law, the order
and divisibility cases, the odd-width restriction, and the CRT values.
The following finite control compares direct affine iteration with
the formula and all three cases over every residue modulo 121 and
two complete periods of block counts: 13,310 source/block cases.
It supports arithmetic implementation; the proof above covers all K.

```sh
python3 - <<'PY'
S=(199,109,129,116,43,133,113,126)
assert sum(S)==8*121
assert sum((-1)**i*s for i,s in enumerate(S))==0
assert next(k for k in range(1,56) if pow(4,k,121)==1)==55
for c in range(121):
    for k in range(1,111):
        value=c
        for _ in range(16*k):
            value=(112-4*value)%121
        assert value==(95+pow(4,16*k,121)*(c-95))%121
        required=(c==95 if k%5 else (c%11==7 if k%55 else True))
        assert (value==c)==required
assert (6508%121,6508%123)==(95,112)
assert (1096%11,1096%123)==(7,112)
print('13310 residue cases passed')
PY
```

No finite-center cycle, infinite seed, or ordinary Lychrel existence
claim follows from these necessary modular filters.
