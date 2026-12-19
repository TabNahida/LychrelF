# Persistent nonpalindromic defects in the base-four auxiliary map

## 1. Results and exact scope

With retained leading zeros, define

    s = c + R_m(c),
    Q(c,m) = (s + R_m(s) + 1, m+1), provided s < 4^m.

The empty word (0,0) is allowed. An outside-in radial description lists
opposite-digit sums, followed by the central digit at odd width. Write
S=(2), A=(1,4,0), and x_m=(4^m-1)/3, the word of m ones.

This note proves three statements.

1. For every m>=0, both maps in Q^2(A[x_m]) exist, and
   Q^2(A[x_m]) has radial description S A[x_m], with the same literal
   center x_m. This gives an infinite Q orbit from each finite seed.
2. Canonical seeds with literal words `010 1^m 031` have no palindromic
   term anywhere on their Q orbits. Their persistent asymmetric cores
   have explicit formulas.
3. The complete set of finite radial words C satisfying
   radial(Q^2(C)) = S radial(C) is a regular language. An exact carry
   construction gives a complete 41-state deterministic recognizer.
   Every accepted word generates an infinite Q orbit.

These are auxiliary-map theorems. Q is not ordinary reverse-and-add.
No ordinary Lychrel number, infinite P orbit, or classification of every
infinite Q orbit is asserted. The existing fixed-period finite-head P
embedding obstruction still applies to the stationary radial tail.

## 2. Radial equivalence and stationary padding

Let a width-n word have opposite digits a_i and a_(n-1-i). Its first
raw column sum is their sum. Thus the complete integer c+R_n(c), and
therefore the Q domain and literal output, depend only on its radial
description. This also holds at odd width, where the raw central sum
is twice the central digit. Any legal splitting of the pair sums gives
the same Q result. Leading zeros must remain in this assertion.

For any center c of width m whose Q step exists, surround c with any
two digits of sum two. Put h=c+R_m(c)<4^m. The first sum has literal
flanks 2 and 2 around h. In the second addition, the low outer column
is 2+2+1=5, producing digit one and carry one into the center. The high
outer block is 2+2=4, producing a new leading one. Consequently,

    Q(S[c]) = 1 Q(c) 1                                    (1)

as a literal word. In radial notation this is S[Q(c)]. The center on
the right has width m+1. Equation (1) proves existence as well as the
identity whenever the inner Q step exists. It iterates to any finite
number of S pairs.

If a radial source C satisfies Q^2(C)=S C, apply (1) inductively:

    radial(Q^(2k)(C))   = S^k C,
    radial(Q^(2k+1)(C)) = S^k radial(Q(C))                (2)

for all k>=0. Both seed maps exist by the hypothesis. Equation (1)
then supplies the domain of each later step. Equality in the hypothesis
is radial; no particular digit split of C is required for survival.

## 3. Deriving the defect family without extrapolation

For a radial prefix T=(t_0,t_1,t_2), define

    U = t_0 + 4 t_1 + 16 t_2,
    V = 16 t_0 + 4 t_1 + t_2,
    M = 4^m,  h = c+R_m(c).

For the prefixes below, U,V<64. If h<M, the first sum is exactly

    U + 64 h + 64 M V.                                  (3)

The three blocks occupy disjoint positions. Reversal preserves their
retained widths. In the second sum let

    U+R_3(V)+1 = L+64 alpha,
    V+R_3(U) = 4 J+r,  0<=r<4.

Then the second output has low three-digit flank L, high three-digit
flank J, and a width-(m+1) middle candidate

    h+R_m(h)+alpha+rM.                                  (4)

Any overflow of (4) increases J; it must be accounted for explicitly.

For A=(1,4,0), the constants are

    U=17, V=32, L=20, alpha=0, J=12, r=1.

Take c=x_m. Then h=2x_m<M and R_m(h)=h. The middle in (4) is

    y_m=M+4x_m=(7M-4)/3 < 4M.

The literal output is `030 y_m 110`; its three outer sums are
B=(0,4,1). Hence

    Q(A[x_m]) = B[y_m].                                 (5)

For m=0, y_0 is the one-digit word `1`. For m>=1, y_m is the
width-(m+1) word `2 1^(m-1) 0`. In either case,

    y_m+R_(m+1)(y_m) = 2 x_(m+1) < 4^(m+1).            (6)

For B=(0,4,1), the constants are

    U=32, V=17, L=50, alpha=0, J=4, r=3.

Use (4) with M'=4^(m+1). By (6), the next middle candidate is

    4x_(m+1)+3M' = 4M'+4x_m.                           (7)

This overflows the width-(m+2) middle once. The high flank increases
from J=4 to J=5; the retained middle is 4x_m, the word `0 1^m 0`.
The second literal output is therefore

    Q^2(A[x_m]) = 0110 1^m 0302.                       (8)

Its outside-in pair sums are (2,1,4,0), with residual center x_m.
This proves Q^2(A[x_m])=S A[x_m]. The first sums in both applications
are within their retained widths by (3), (6), and V<64. The overflow
in (7) occurs only in the final output construction; it does not make
either Q input invalid.

## 4. Literal infinite orbits and palindrome avoidance

Choose the canonical seed C_m=`010 1^m 031`. Its value and width are

    c_m = 4*4^(m+3)+64*x_m+13,      n_m=m+6.

Let U_m be `030 y_m 110` from (5), and V_m be `0110 1^m 0302`
from (8). Equation (1), radial dependence, and (8) give exact literal
formulas, for every k>=0:

    Q^(2k+1)(C_m) = 1^k U_m 1^k,
    Q^(2k+2)(C_m) = 1^k V_m 1^k.                       (9)

C_m has different outer digits, zero and one. U_m has matching outer
zeros but different second digits, three and one. V_m has different
outer digits, zero and two. Equal padding with ones cannot remove
those asymmetric pairs. Thus C_m and every term in (9) are
nonpalindromic, and every Q step exists by Section 2.

For m=0 the first terms, with leading zeros retained, are

| Time | Value | Width | Literal base-four word |
| ---: | ---: | ---: | --- |
| 0 | 269 | 6 | `010031` |
| 1 | 3156 | 7 | `0301110` |
| 2 | 5170 | 8 | `01100302` |
| 3 | 78161 | 9 | `103011101` |
| 4 | 282825 | 10 | `1011003021` |
| 5 | 1361221 | 11 | `11030111011` |

The smaller retained-width seed (52,5), word `00310`, maps directly
to (269,6). It too has an infinite nonpalindromic Q orbit. Minimality
among all infinite Q seeds is not claimed.

## 5. Exact local carry relation

For one Q map, use an outside-in state

    q=(c,d,e,f,k).

c,d are the first addition's low and high outside carry bits; e,f
are the second addition's outside carry bits. The pending digit k is
the previous high output digit. Initially the first addition has
exterior carries (0,0), enforcing the Q domain. The second addition
has initial low carry one and final high carry h. Its possible roots
are exactly

    (0,0,1,h,h),  h in {0,1}.                           (10)

For an input pair sum s, the inside carries c',d',e',f' and digits
u,v,a,z satisfy

    s+c       = u+4c',
    s+d'      = v+4d,
    u+v+e     = a+4e',
    u+v+f'    = z+4f,                                  (11)

where all carries are bits and all digits lie in 0..3. The output pair
sum is a+k, and the next state is (c',d',e',f',z). The pending digit
is needed because Q adds one retained digit, offsetting the output
radial pairing by one position.

Equations (11) enumerate all legitimate column additions. Conversely,
consistent states join neighboring columns, and every s in 0..6 has
a legal source digit split. Together with the following middle
closures, these equations are sufficient, not only necessary.

For an even-width source with no unprocessed digit, close(q,empty)
returns k exactly when c=d and e=f. This k is the output's central
digit. For an odd-width source with central digit x, compute

    2x+c = z+4d,   2z+e = a+4f,   0<=z,a<4.           (12)

If both equations hold, close(q,x)=a+k, the output's central pair
sum. Otherwise reject. The even closure includes the empty source.

## 6. Recognizing every two-map growth seed

Run two copies of (11) in sequence. A combined state is (q_0,q_1,p),
where p is a pending source sum. Initially take every pair of roots
from (10) and set p=2, the desired new outer pair.

For each input pair sum s, take all legal transitions

    q_0 --s/t--> q_0',     q_1 --t/u--> q_1'.

Keep exactly those with u=p and advance to (q_0',q_1',s). This delay
aligns the final output S C with the original source C. After all
original radial pairs have been processed, close as follows.

* Even original width: let x=close(q_0,empty). Accept exactly when
  x exists and close(q_1,x)=p.
* Odd original width with central digit x: let t=close(q_0,x).
  Take one more second-map transition q_1 --t/u--> q_1'. Accept
  exactly when u=p and close(q_1',empty)=x.

The second map has one additional center pair in the odd case; the
extra transition is essential. The empty source is accepted: its
first output is the central digit one and its second output has pair
sum two. Missing or inconsistent closures are rejected.

Soundness follows by reconstructing both complete literal Q additions
from (10)--(12). The output pair comparisons and final closure impose
exactly S C. For completeness, any actual two-map growth return has
specific carry bits and output digits; those choices form a path in
this construction and pass the center checks. Radial dependence
ensures that the intervening first-map output needs no additional
digit-split consistency condition beyond its radial sums and center.
Therefore acceptance is equivalent to the growth equation at every
finite width.

The reachable subset construction has 41 deterministic states,
containing 112 distinct combined carry states in total. Every subset
has seven transitions, including transitions into the empty rejecting
subset, and separate even and odd acceptance labels. These finite
counts are computed by exhausting the graph to closure; the validity
at unbounded width follows from the local proof above.

## 7. Exact counts and finite controls

The table counts radial descriptions, not literal integers or distinct
Q orbits. Multiple descriptions can lead to the same future orbit.

| Width | Accepted radial seeds | Width | Accepted radial seeds |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 11 | 10 |
| 1 | 1 | 12 | 13 |
| 2 | 1 | 13 | 17 |
| 3 | 1 | 14 | 23 |
| 4 | 1 | 15 | 31 |
| 5 | 1 | 16 | 42 |
| 6 | 2 | 17 | 58 |
| 7 | 3 | 18 | 78 |
| 8 | 4 | 19 | 104 |
| 9 | 6 | 20 | 140 |
| 10 | 8 | 21 | 187 |

The certificate stores exact graph counts through width 40. An
independent validator checks every accepted and rejected radial source
through width 12 using literal column addition and compares complete
accepted sets: 215,689 radial sources, of which 52 are accepted. It also
checks all 21,845 literal source words through width seven, including
every split of every radial pair that occurs there.
It reconstructs all 287 deterministic transitions by independently
enumerating all four inward carry bits, and checks all even and odd
center acceptance labels. Defect-family literal controls use
0<=m<=32 and times 0..64; these controls do not replace the proof.

New code and records are bound to the frozen auxiliary checkpoint
`results/auxiliary_checkpoint_verification.json`, SHA-256
`659f70e8a32e23fd2cd4cdf484853e726942db2f8413aa9f71354f9c306be8c1`.
All 1169 non-overview bindings are rechecked without changing them.

Run from the repository root:

```sh
python3 scripts/certify_quaternary_auxiliary_defects.py
python3 scripts/validate_quaternary_auxiliary_defects.py
python3 -m unittest tests.test_quaternary_auxiliary_defects
```

Implementation: [quaternary_auxiliary_defects.py](../lychrelf/quaternary_auxiliary_defects.py).
Validator: [validate_quaternary_auxiliary_defects.py](../scripts/validate_quaternary_auxiliary_defects.py).

## 8. What this changes and what remains open

The [earlier all-ones example](auxiliary-image-restrictions.md) proved
infinite Q continuation with palindromic terms. Equations (8)--(9)
prove that a finite asymmetric defect can persist indefinitely, and
the exact language recognizes many more growth seeds than this one
explicit family.

Every orbit certified here grows by stationary exterior pairs S=(2).
After complementing base-four digits, that expanding exterior has
pair sums four. The [finite-period finite-head embedding obstruction](quaternary-auxiliary-embedding-obstruction.md)
still excludes the previously proposed P embedding of such a tail.
A new defect does not invalidate that theorem. An embedding using
moving or aperiodic boundaries, or a different algebraic relation to
ordinary reverse-and-add, would need its own construction and proof.

The automaton classifies exactly the two-map equation Q^2(C)=S C. It
does not show that every surviving Q orbit eventually enters that
language, nor exclude other growth rates or longer temporal cycles.
An eventual-entry theorem or an explicit different growth mechanism
would be a separate next research result.
