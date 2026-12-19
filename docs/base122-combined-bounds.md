# Combining exact exterior forcing with the filtered center census

## 1. Result and dependencies

Every narrow base-122 center of retained width at most fourteen has
finite lifetime, with at most 314 successful maps. This is a bound for
the selected center map F, not for ordinary reverse-and-add. It does not
exclude an infinite broad center at arbitrary width or prove universal
termination. In particular, it does not settle the exceptional broad
return-cycle classes at widths eight and nine.

The proof combines two independently checked packages:

* [Recurrent exteriors and finite escape](base122-recurrent-centers.md)
  force a four-pair prefix after one map of a sufficiently long segment
  and bound the additional lifetime of a padded center.
* [The complete finite center census](base122-center-search.md)
  checks all even-width radial centers through six and all odd-width
  radial centers congruent to 112 modulo 123 through seven.

The extra ingredient is that the odd residual centers extracted from an
actual even-width narrow source automatically have the required residue.
This makes the filtered odd census sufficient here. It does not turn
that census into termination of arbitrary odd-width broad sources.

## 2. A necessary residue of every actual odd-width output

Set b=122, B=b^n, J_n(c)=B-1-c, and

    h=c+R_n(c)+1-B,
    Fhat(c,n)=(113B-1-h-R_n(h), n+1), 0<=h<B.

F is the restriction with h+R_n(h)>=B. For every retained n-digit
integer x, reversal satisfies

    R_n(x)=(-1)^(n-1)*x modulo 123.

For positive even n, this gives h+R_n(h)=0 modulo 123 and B=1 modulo
123, so every actual output has value 112 modulo 123. The width-zero
case has h=0 and output 112 directly. No restriction on the source's
residue or on the second overflow is needed.

Let P=(199,109,129,116), and write U(D)=P[J(D)]. This adds four pairs,
or eight digits, retaining the actual middle digit. At odd residual
width r, opposite digits have the same alternating weight modulo 123.
The exterior contribution is

    199-109+129-116=103.

The interior is shifted by four positions, so its sign is unchanged.
Also b^r=-1 modulo 123, hence J_r(d)=-2-d. Therefore

    U(d)=101-d modulo 123.

This involution fixes 112. Consequently, whenever an even-width source
has time-one output U(D), its odd-width residual D satisfies d=112
modulo 123. The statement is independent of exterior digit splits.

## 3. Finite forcing and the lifetime calculation

Lifetime counts successful maps before the next domain failure.
The recurrent-center package proves these two facts at every width:

1. A narrow seed of width at least eight that succeeds for 29 maps
   has time-one radial prefix P. The proof uses a complete acyclic
   dead-prefix quotient of maximum rank 27. With only 28 successes,
   the time-one prefix might still have rank 27; this explains 29.
2. If a broad center D has finite lifetime L, every legal U(D) has
   narrow lifetime between L+1 and L+27. Its first L maps transport
   the inner orbit exactly. One more map departs to a prefix of rank
   26, giving the upper bound.

Take a narrow source of width n>=8. If its lifetime is below 29, it
is at most 28. Otherwise its first image is U(D), with retained width
r=n-7 for D. A broad lifetime bound B_r for every possible such D gives

    lifetime_F(source) <= max(28, 1+B_r+27).

When n is even, Section 2 puts D in the census's odd-width class.
When n is odd, r is even and the census through r=6 is unrestricted.
The complete census therefore supplies the following bounds:

| Narrow initial width n | Residual width r | Required residual class | Radial sources checked | Broad bound B_r | Narrow bound |
| ---: | ---: | --- | ---: | ---: | ---: |
| 8 | 1 | 112 modulo 123 | 1 | 3 | 31 |
| 9 | 2 | unrestricted | 243 | 130 | 158 |
| 10 | 3 | 112 modulo 123 | 241 | 129 | 157 |
| 11 | 4 | unrestricted | 59,049 | 166 | 194 |
| 12 | 5 | 112 modulo 123 | 58,569 | 165 | 193 |
| 13 | 6 | unrestricted | 14,348,907 | 262 | 290 |
| 14 | 7 | 112 modulo 123 | 14,232,249 | 286 | 314 |

All these census rows have zero cap survivors and an independently
reconstructed failure histogram. Every representative's first output
depends only on its radial data, so the bounds apply to all literal
digit splits. A seed of width n<8 either fails before reaching width
eight or reaches it after 8-n successes. Its lifetime is at most 39-n.
Thus convenient bounds at widths zero through fourteen are

    (39,38,37,36,35,34,33,32,31,158,157,194,193,290,314).

These are structural upper bounds, not claims of sharp maxima. Their
nonmonotonicity is harmless: the bound at one width is obtained from a
different residual class than the next. Each is independently valid.
Every selected positive-half-block narrow return cycle in these widths
is also excluded, since such a cycle would imply infinite persistence.

## 4. Why the argument stops here

At narrow width fifteen, stripping yields an even residual of width
eight. The available census at that width imposes residue 95 modulo
121. An arbitrary actual image does not have this residue: the exact
formula is Fhat(c)=112-4c modulo 121. The width-fifteen conclusion
therefore does not follow from these data. At width sixteen the
residual width-nine census likewise has an additional modulo-121
restriction that the image argument does not supply.

The exact residual image language in
[the image theorem](base122-center-images.md) can constrain incoming
return vertices further. Its membership alone does not prove forward
persistence or impose the missing modulo-121 condition here. No
all-width extrapolation is made.

## 5. Verification and reproduction

The combination checker freshly binds both prerequisite certificates
and their successful independent validation reports. It checks the
precise rows and filters used above, the escape ranks and forcing
threshold, and every numerical bound. It independently replays the
residue identities with literal integers on complete small radial
domains and performs mutation controls for missing rows, survivors,
altered ranks, and an invalid modulus restriction.

It does not rebuild the 86,097,312-source census. That computation is
recorded by the separate search validator; the combination checker
requires its report to match the certificate's current bytes. The
unbounded modulo-123 result follows from Section 2's algebra, not from
the small controls. All inputs, including this derivation and the
checker, are recorded in the combination report's source hash map.

```sh
python3 scripts/validate_base122_combined_bounds.py
python3 -m unittest tests.test_base122_combined_bounds -v
```
