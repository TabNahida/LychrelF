# Exact one-predecessor refinement of the summary relation

Fix `b=16t+3`, integer `t>=1`, and write `m=8t+1=2a+1`,
`a=4t>=4`. All words have positive retained width, including leading
zeros. The summary and Q conventions are those of
[the exact successor relation](odd-summary-successor-language.md).

Requiring the source itself to be an actual Q image removes exactly
eight of the 39 edges in the previous induced graph. Six removals are

    000011 -> 011000, 011011, or 100100,

at either source parity. The other two are the odd-source edges

    000000 -> 001011,   011011 -> 001011.

Every remaining edge has an actual two-step witness in every allowed
base. Thus the refined relation has 16 even-source and 15 odd-source
edges, exactly 31 in total. This asserts individual edge attainment
with one genuine predecessor. It does not assert arbitrary path
attainment or unlimited predecessor depth.

## 1. A necessary local condition on an image

The exclusions below hold even for the larger image language

    Y=U+R_n(U)+1, width w=n+1, n>=1.                    (1)

Write `y_i` for its low-first digits and `k_i` for the addition carries
in (1), with `k_0=1`, `k_n=f=y_n`. For `0<=i<n`,

    y_i=P_i+k_i-b*k_(i+1),  P_i=P_(n-1-i).

Comparing opposite old positions gives

    y_i-y_(n-1-i)
      =k_i-k_(n-1-i)-b*(k_(i+1)-k_(n-i)).              (2)

If `0<y_i<b-1`, the outgoing carry difference in (2) must be zero:
a nonzero difference could fit two legal digits only at the extreme
pair `(0,b-1)` or `(b-1,0)`. In particular, if `y_0>0`, its initial
and final outgoing carries agree, `k_1=f`, and

    y_(w-2)=y_0-1+h,  h=k_(n-1) in {0,1}.             (3)

The same conclusion at the outside follows directly by treating the
only exceptional raw pair `P_0=b-1`, which gives `y_0=0`.

## 2. A 000011 image has only two successors

The previous complete spatial preimage table gives two possibilities
for a source with summary `000011`:

* Outside radial sum `A_0=m`, inner first carry zero and second row
  `00`: its next summary is `000000`.
* Outside sum `A_0=m-1`, inner first carry one and second row `11`:
  its next outside pair is neutral, `b-1`.

Consider the second case when the source Y satisfies (1). Its high
digit f is a bit, so `y_0=m-1-f>0`; (3) gives
`y_(w-2)<=m-1`. The inner word cannot be empty, since its first carry
is one. It cannot be a single digit either, since that digit would
be at most `m-1` and its doubled value below b. Thus it has a genuine
outside pair

    A_1=y_1+y_(w-2)<=3m-1.

Its first carry one requires `A_1>=b-1`. Every wrapper in
`b<=A_1<=3m-1` has the constant summary `100100`, contradicting the
required second row `11`. Hence `A_1=b-1`. The first-sum digits of
this neutral pair are `b-1,0`, so their opposite sum is `b-1`.
The next second low carry entering it is zero, and its low output
digit is therefore `b-1`. The previous high output digit is also
`b-1`. The output's inner outside pair is consequently `2b-2`, whose
wrapper is constant `111111`. Its outer neutral wrapper sends this
to `111100`.

We have proved, without freeing any interior carry,

    Phi(Y)=000011 and Y satisfies (1)
      => Phi(QY) in {000000,111100}.                   (4)

The second alternative is terminal: its first carry is one.

## 3. No second image has summary 001011

First, a positive even-width word has summary `001011` if and only if
every genuine radial pair equals m. Indeed, only the wrapper `A=m`
can produce this table; its required inner table is again `001011`,
or the empty table at the final cut. This proves both directions by
induction using the complete spatial classification.

Suppose for contradiction that Y satisfies (1), QY is defined, and
`Z=QY` has all radial pairs m. The integer Z is odd. Since m is odd,
its number of pairs is odd, so its width is 2 modulo 4 and Y's width
w is 1 modulo 4. An image has width at least two, leaving `w=5`
or `w>=9`.

We spell out the carry argument to avoid replacing a finite center
by unrestricted pairs. For the first sum of Y, let `l_j` enter its
low column j and `r_j` leave the opposite high column outward.
Let `A_j` be the source pair and `U_j` its opposite first-sum digits.
For genuine pairs,

    U_j=2A_j+l_j+r_(j+1)-b*(l_(j+1)+r_j).              (5)

The second-addition low carries are `delta_j`, and its high outward
carries are `rho_j`. The new radial pair j>=1 joins low column j
to the old high column of pair j-1. These equations also keep the
actual inward carry r fixed rather than choosing it freely.

The exact outside law with target pair m forces

    A_0=a or a+m,  r_1=0.

The exceptional zero-head case cannot give m. In the two cases the
outside opposite sum is respectively `m-1` or `3m-1`, and the low
second carry `delta_1` is respectively zero or one. The equation
for the next target pair m simplifies in both cases to

    U_1-b*delta_2=1-rho_1.

Since `r_1=0`, we have `A_1<=b-1`. Together with `l_1=0`, this
forces `l_2=0`; at the neutral endpoint `A_1=b-1`, the high-column
condition also forces `r_2=0`. Thus `U_1=2A_1+r_2`.
The second high-column equation shows
that the displayed equality permits only `U_1=1` or `U_1=b`.
But (3) gives `A_1>=A_0-f-1>=a-2>=2`, excluding one. Therefore

    A_1=m, r_2=1, delta_2=rho_1=1, l_2=0.             (6)

If `A_0=a+m`, the same lower bound gives `A_1>=a+m-2>m`.
Hence `A_0=a`. Put `g=k_(n-2)`. Equations (3) and (6) give

    y_0=a-f,
    y_1=a+2+f-h.

This y_1 is strictly between zero and b-1. Applying (2) at i=1
therefore gives `k_2=h` and

    y_(w-3)=a+2-h+g in [a+1,a+3].                     (7)

At w=5 this is the center digit. Its double is at most
`2a+6=m+5<b`, contradicting the required carry `r_2=1` in (6).
Thus w>=9, and the next two pairs used below are genuine.

From `r_2=1`, pair A_2 is at least b-1. The neutral case gives
`U_2=b-1` and low output zero; its previous high output is only
`rho_2<=1`, making the new pair incompatible with target m.
In the other case `A_2>=b`, (5) gives

    U_2=2(A_2-b)+r_3 <= m+4 < b-1,

where (7) bounds the high digit of A_2. Thus `rho_2=delta_3=0`.
The target pair equation now gives `U_2=m-1`, hence

    A_2=b+a, r_3=0, l_3=1,
    y_2=b-2+h-g.                                      (8)

For `y_2<b-1`, equation (2) forces `k_3=g`. If `y_2=b-1`,
then `h=1,g=0`; a putative `k_3=1` would make its opposite digit
exceed b-1 in (2). Thus `k_3=g` also in this endpoint case. With
`j=k_(n-3)` we obtain

    y_(w-4)=b-2-g+j >= b-3.

Consequently `A_3>=b-3`; on the other hand `r_3=0` requires
`A_3<=b-1`. There are only three cases. For `A_3=b-3` or `b-2`,
equation (5) yields `U_3=2A_3+1+r_4`, whose next low digit is at
least b-5 and whose second high carry `rho_3` is one. Its new radial
pair is this low digit plus the previous high digit `(m-1)+rho_3=m`,
and is therefore strictly larger than m. For `A_3=b-1`, we must have
`r_4=0`, giving `U_3=b-1`; its low digit b-1 already exceeds m.
All three cases contradict the constant target pair m.

Thus no Q output from any word in the larger image language (1)
has summary `001011`. In particular,

    Phi(Q^2 X) != 001011                              (9)

whenever the two maps are defined from a positive-width X.

## 4. Exact attainment and consequences

The certificate contains 31 affine predecessor words X, one per
remaining edge. Both QX and Q²X are literal, defined outputs. Thirty
recipes have constant carry patterns for every real `t>=1`. The
last uses

    X=[6t-1,16t+2,16t+2,8t-1,4t+3,0],

and realizes odd-source `011011 -> 000011`. Its summary evaluation
changes carry pattern at t=1, so the certificate verifies t=1 by
integer arithmetic and proves all affine carry inequalities for t>=2.
The predecessor word itself is affine uniformly. As in the prior
certificate, a digit-range inequality on a half-line is proved by
its slope and its value at the endpoint; no sampled interpolation
is used as an unbounded proof.

Equations (4) and (9), combined with the previous exhaustive table,
leave exactly these witnessed edges. After two or more actual maps,
`001011` is absent even as a source vertex, leaving at most 30 edges
on twelve parity-labelled vertices for later transitions. Exact
attainment at that greater predecessor depth is not asserted here.
Any nonterminal occurrence of `000011` after the first image must
be followed by `000000`.

The exact power collapse `Q(C)=b^width(C)` requires source summary
`001011`, so it cannot occur at the third or any later defined map
of an actual trajectory from a positive-width initial word. This
statement refers to that exact retained power, not to arbitrary
occurrences of powers at other retained positions.

Run `python3 -B scripts/verify_odd_summary_image_provenance.py`.
The [report](../results/odd_summary_image_provenance.json) records
all affine traces, independent complete radial-profile controls,
selected integer evaluations, and source hashes. Neither this
finite-depth theorem nor its graph establishes universal D4
return exclusion or a Lychrel number.
