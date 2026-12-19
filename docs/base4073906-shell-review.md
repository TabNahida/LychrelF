# Independent review of the ordinary base-4073906 Lychrel family

No conceptual defect was found in the outer arithmetic, literal
four-phase identities, nonpalindrome argument, or parameter quantifiers
of [the family proof](base4073906-shell-family.md). The conclusion
is an infinite family of ordinary Lychrel numbers in base 4073906,
including the complete stored 1,583,958-digit seed. The review preserves
every owner source and artifact and binds their bytes in its companion
report.

## 1. Outer existence and minimality

The modular checks prove the exact order h, not just an exponent:
`(-2)^h=1`, and dividing h by each distinct prime factor gives a power
different from one. If the true order were a proper divisor of h,
it would divide h/q for some such prime q, contradicting a check.
The displayed factorization covers all prime factors of h.

The exponent j lies strictly between zero and h and satisfies
`(-2)^j=3`. Hence it is the unique representative of that discrete
logarithm modulo h. The cyclic subgroup has only one element of order
two, namely the power h/2. Its value differs from -1 modulo the
composite modulus, proving that -1 is absent from this subgroup.
No cyclicity of the full unit group or primality of the modulus is
assumed. The prior outer theorem then gives exactly `a=h-j=791970`;
its forbidden-boundary condition is satisfied. This is minimality
within the specified outer architecture, not global seed minimality.

The base-52866 obstruction is also sound: an exponent annihilating
-2 must annihilate every element of its generated subgroup. The
displayed value of `3^25780 mod105739` is different from one, which excludes
three from that subgroup at every exponent, without a logarithm scan.

## 2. Finite outer words and the core widths

The scalar predecessor recursion and the three-variable digit recursion
agree, with `c_i=s_i mod2`, `e_i=c_(i-1)`, and
`d_i=(s_i+c_i-4e_i)/2`. The exceptional initial parity is handled
explicitly by `e_0=c_0=0`. There are a-2 backward states, so the two
endpoint digits give U exactly a digits. The first target occurs at
the final saved state; the minimum-width claim has no off-by-one gap.

The focused review reconstructs every U digit from the scalar sequence,
parses and hashes the entire stored seed, and separately checks the
four outer equations by exact digit columns. The construction of P
as the complement of U with its first digit incremented gives
`p=b^a+b^(a-1)-1-u`. The checked first equation also verifies the
divisibility and range required in the definition of V. No enormous
integer or floating-point approximation is needed for these equalities.

The five core words have widths 17,18,18,19,19. Independent small-integer
arithmetic checks all four half-steps, their exact width bounds, and
the final literal word `[b-1]+W+[0]`. The minimum core width 17 relies
on the separately completed all-base bounded-width classification and
its independent reconstruction; this review checks that dependency's
status and minimum, without rerunning that broad enumeration.

## 3. Literal identities cover every integer k >= 1

For each block, its contribution to a concatenated word is its value
times b raised to the sum of the widths of all later blocks. A run of k+e
zeroes contributes no value and multiplies the preceding value by
`b^e X`; a run of maximum digits contributes `b^e X-1`, with `X=b^k`.
Outer widths are represented by `C=b^(a-1)` or `bC`, and core widths
by their exact small powers of b. Reversing the block order and each
fixed block constructs the literal reversal polynomial.

The review uses this suffix-product expansion independently of the
owner validator's iterative concatenation implementation. It recovers
all eight displayed value/reversal polynomials. Reduction by the four
outer identities and the verified core half-steps makes all four
transition differences identically zero. The final comparison replaces
X by bX, giving the parameter increment k -> k+1 exactly.

All run lengths are nonnegative for k>=1, including empty runs at k=1.
Therefore the formal identities are identities of the stated digit
words throughout that domain; there is no asymptotic lower threshold,
polynomial fit, or inference from the finite k controls.

## 4. Ordinary reversal and nonpalindromicity

The leading digits are 1 and b-1, so every phase word is a canonical
positive numeral. Its literal fixed-width reversal consequently equals
ordinary numeral reversal. The endpoint pairs are `(1,b-3)` and
`(b-1,b-2)`, unequal in this base for every k and every phase. Empty
inner runs at k=1 do not affect these endpoints.

The four identities cover every addition, not only every fourth
iterate. Induction therefore proves that no ordinary reverse-and-add
iterate of any A0(k) is palindromic. The parameter increases the length
by two digits, so the family also contains infinitely many distinct
integers. The first length is `2a+17+1=1583958`. Nothing here asserts
a decimal-base result, literature novelty, or a globally smallest seed.

## 5. Reproducible focused review

```bash
python3 scripts/review_base4073906_shell.py
```

The script imports no producer or existing validator arithmetic. It
rechecks the modular order certificate, complete seed and scalar path,
four outer column identities, four core half-steps, all eight formal
polynomials, four all-parameter transitions, and the endpoint and width
conditions. The owner's additional full-word transitions at selected k
remain separate implementation controls. No owner artifact writer or
large bounded-width search is rerun.
