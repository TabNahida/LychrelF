# Elementary index bounds for rationally split suffix columns

Every rationally split column in the canonical nonpositive norm band has
an explicit all-index bound. At seven suffix edges there are 25 odd and
23 even such columns. Their complete support contains **1,400,796 forms**,
and none has a valid integer center at any hierarchy index or base.

The bound uses integer Lucas factorizations and a positive quadratic
identity. The seven-edge certificate needs only **102 positions on the
support grids**, yielding 52 arithmetic candidate rows and 28 index/base
pairs. Complete digit reconstruction excludes all 52 rows. No divisor
targets or modular orbits are enumerated, and no index cutoff is assumed.
The other 204,058,308 seven-edge supported forms remain outside this result.

## 1. Canonical numerators as one Lucas sequence

Use the all-length first-edge lattice established in
[the seven-edge numeric note](dyadic-seven-numeric.md). For suffix length
`k>=2`, put

```text
sigma=(2a+8c)/15, j=d+sigma=4r, L=4^k.
```

The canonical C numerator is odd at every nonnegative index and obeys

```text
C0=a+10c+16d,
C1=9a+26c+64d,
C2=49a+170c+256d,
C_(n+3)=64C_n+12C_(n+1)-3C_(n+2).
```

Define the integer Lucas sequence

```text
U0=0, U1=1, U_(m+2)=U_(m+1)-4U_m.
```

The exact all-length identities are

```text
C_n=-U_(2(n+k+2))  +64r*4^n  [odd],
C_n= U_(2(n+k+1)+1)+64r*4^n  [even].
```

Here is an induction proving the phase shifts. Set `r=0`, hence
`d=-sigma`, and define `F(a,c)=(-17a+22c)/15`. The first two C values
are `F(a,c)` and `F(-3a+2c,-2a-4c)=(7a-122c)/15`. The row transfer has
characteristic polynomial `z^2+7z+16`, as does the resulting central
sequence. Odd rows start at k=0 with `(-1,4)` and k=1 with `(11,-14)`;
their F values are `7=-U4` and `-33=-U6`. Even rows at k=1 and k=2
have F values `5=U5` and `13=U7`. Taking every second term of U gives
the same recurrence because its roots have sum one and product four.
Induction in k and n proves both central formulas. Changing d by 4r
adds `64r*4^n` to C, since the d coefficient is `16*4^n`.

All U terms from index one onward are odd. This also follows for the
canonical C sequence from its three odd initial values and recurrence.
In particular C cannot vanish at any nonnegative index.

## 2. Integer factors and positive norms

Let `V_t=2U_(t+1)-U_t`. The Lucas identities give

```text
U_(2t)=U_t*V_t,
V_t^2+15*U_t^2=4^(t+1).
```

They follow from the two roots of `z^2-z+4`, or by the addition identity
and the invariant
`U_(t+1)^2-U_t*U_(t+1)+4U_t^2=4^t`. For odd centers use
`t=n+k+2`, `u=U_t`, `v=V_t`. Then

```text
L*C_n=r*v^2-L*u*v+15r*u^2,
v^2+15u^2=4^(n+k+3).                         (1)
```

For even centers, use `t=n+k+1` and define

```text
x=U_(t+1)-2U_t, y=U_(t+1)+2U_t.
```

The identity `U_(2t+1)=U_(t+1)^2-4U_t^2` yields

```text
L*C_n=10r*x^2+L*x*y+6r*y^2,
5x^2+3y^2=8*4^(n+k+1).                       (2)
```

These equations are exact integer identities. The positive norms supply
growth even when the original recurrence exhibits cancellation.

## 3. The split-column theorem

Suppose `|C_n|<=B`, where B is a positive integer. Define

```text
Delta=L^2-60r^2  [odd],
Delta=L^2-240r^2 [even].
```

Assume `Delta=h^2` for an integer `h>0`. A zero discriminant is
impossible for nonzero L because 60 and 240 are not rational squares.
The following necessary bounds hold:

| Case | Necessary inequality |
| --- | --- |
| Odd, r=0 | `4^(n+k+3) <= 15B^2+1` |
| Even, r=0 | `8*4^(n+k+1) <= 5B^2+3` |
| Odd, r nonzero | `h^2*4^(n+k+3) <= 8L^3*(L+h)*B^2` |
| Even, r nonzero | `h^2*4^(n+k+1) <= 5L^3*(L+h)*B^2` |

Each left side increases by four per index step. Its first violation
excludes that index and every later index, giving an effective bound
with integer arithmetic alone.

For the central odd case, `C_n=-uv`, where u and v are nonzero odd
integers. The identity

```text
15u^2v^2+1-(v^2+15u^2)=(v^2-1)*(15u^2-1)>=0
```

proves the first inequality. For central even columns, `C_n=xy` with
nonzero odd x,y, and

```text
5x^2y^2+3-(5x^2+3y^2)=(y^2-1)*(5x^2-3)>=0
```

proves the second.

For odd `r!=0`, factor (1):

```text
X=2r*v-(L+h)*u, Y=2r*v-(L-h)*u,
X*Y=4r*L*C_n.
```

Because C, r, and L are nonzero, X and Y are nonzero integers. Thus,
with `P=4*abs(r)*L*B`, both absolute factors are at most P. Subtracting
and adding the factors gives

```text
abs(u)<=P/h,
abs(v)<=P*(L+h)/(2*abs(r)*h).
```

Substitute these into the positive norm in (1). Using
`60r^2=L^2-h^2` simplifies the resulting bound to the third inequality.

For even `r!=0`, factor (2):

```text
X=20r*x+(L+h)*y, Y=20r*x+(L-h)*y,
X*Y=40r*L*C_n.
```

With `P=40*abs(r)*L*B`, this gives

```text
abs(y)<=P/h,
abs(x)<=P*(L+h)/(20*abs(r)*h).
```

The positive norm in (2), followed by `240r^2=L^2-h^2`, gives the fourth
inequality. This proof applies at every canonical suffix length k>=2.
It does not give an index bound for nonsquare discriminants: the two
factors would not be integers, and a nonzero factor could be arbitrarily
small without contradicting the integer product bound.

## 4. A uniform B for every form in a support column

The [primitive conic theorem](suffix-primitive-conics.md) and first-edge
lattice give

```text
Q(r,w)=12r^2-27rw+18w^2-A_k, w=(d+e)/15,
Zodd=25*odd_part(abs(Q)),
A_k=8*16^(k-2) [odd], 2*16^(k-2) [even].
```

An integer center requires `C_n | D_n`, hence `C_n | Zodd` and
`|C_n|<=Zodd`. The constant Q is one modulo three and never zero.
For each saved support fibre take its exact least and greatest e.
The quadratic is convex in w, and

```text
72*(Q+A_k)=(36w-27r)^2+135r^2>=0.
```

Therefore `Qmax=max(A_k,abs(Q(left endpoint)),abs(Q(right endpoint)))`
is a valid absolute bound throughout the interval, including any holes
in actual support. Set `B=25*Qmax`. This is deliberately conservative;
it needs neither factorization nor enumeration of individual forms.

At k=7 all split r values are:

```text
odd: 0 and +/-{231,416,640,1024,1220,1368,1536,1792,1904,1978,2048,2112},
even:0 and +/-{208,320,512,610,684,768,896,952,989,1024,1056}.
```

Exhaustively testing the 6,346 saved column discriminants proves that
these are all such seven-edge columns. They contain 992,969 odd and
407,827 even supported forms. The largest derived index bound is 47.
The central columns `d=-26970` odd and `d=-6526` even have bounds 29
and 27, respectively. These values are conclusions of the inequalities,
not search limits selected in advance.

## 5. Complete arithmetic filtering on support grids

For fixed n,d write

```text
D_n(e)=beta_n+S_n*e, S_n=16*4^n.
```

The initial beta values are `-2a-4c`, `-18a-52c`, `30a-84c`, and beta
obeys the same third-order recurrence as C. Since C is odd,
`gcd(C,S)=1`. Directly solving the congruence for e across the interval
would inspect 1,834 positions in this subcase.

Use the actual support grid `e=e_min+15j` instead. The exact congruence
is

```text
15S*j = -beta-S*e_min mod abs(C).
```

Let `g=gcd(15S,abs(C))`. If g does not divide the right side there are
no positions. Otherwise divide by g and invert modulo `abs(C)/g`.
This gives one complete residue class of j. Enumerating it only within
the saved bitset width produces 102 positions; 88 are actually supported.
Check positive integral base `b=-(beta+S*e)/C` and the exact chain condition
`2n+4<=v2(8b^2+29b+38)`. The congruence `b=2 mod16` follows from
`beta+2C=0 mod16`, and is checked explicitly. Exactly 52 rows survive,
representing 28 distinct `(n,b)` pairs with maximum base 25,986.

The independent verifier searches bases instead: solve
`C*b=-beta-S*e_min mod 15S`, intersect with the exact base interval
obtained from the e endpoints, then reconstruct e and check support.
It obtains the same 52 rows without importing the producer or its
bound module. It propagates the original P,Q,R,S hierarchy coefficients
instead of the producer's third-order C,beta recurrence.

All 28 pairs occur in the already certified complete bounded
[seven-edge numeric domain](dyadic-seven-numeric.md). That domain was
not imposed as a base cutoff here: the unrestricted arithmetic stage
first produced the pairs, and only then were they located in the frozen
numeric result. Their complete frontiers have 13 accepted occurrences
before filtering by column; none belongs to the 48 split columns.
The independent validator replays all 28 frontiers from the raw digit
equations, including every terminal incoming edge. The six terminal
merges in the two binary pairs are retained; no preterminal merge occurs.

## 6. Evidence, limits, and reproduction

The initial route was the central `r=0` second-order recurrence. The
Lucas product identities supplied the missing growth bound and exposed
the larger square-discriminant class. A full seven-edge divisor scan
was not launched. The saved certificate records all split columns,
their endpoint bounds, every derived index inequality, every index
congruence decision, all 102 grid probes, all 52 candidates, and all 28
numeric frontiers. It also retains the 1,834-position direct-e comparison.

```bash
python3 scripts/certify_suffix_seven_split_columns.py
python3 scripts/validate_suffix_seven_split_columns.py
python3 -m unittest tests.test_suffix_split_index
```

Outputs are `results/suffix_seven_split_columns.json` and its
`_validation.json` counterpart. All arithmetic uses unbounded Python
integers. The frozen lattice checkpoint is
`3448517d3492e81e817cfc0089f34f0a8a03f533d7c839595e05fdac2ed3ad36`.
The all-length index theorem is proved by the displayed identities and
inequalities; finite controls check its implementation. The finite
classification covers exactly the 48 split seven-edge columns, not
all seven-edge forms, arbitrary suffix languages, or ordinary Lychrel
existence. Literature novelty is not asserted.
