# Actual three-map entry at every sufficiently large width in a dyadic family

## 1. Statement and the fixed-prefix premise

Let k>=4, b=3*2^k-1, and suppose b is stationary-positive for the
retained-width auxiliary map Q. Write S for its stationary word of L
radial pairs. The frozen [late-critical construction](odd-late-critical.md)
gives three complete carry paths W3->W2->P->S, with W3,W2,P different
from S. This note proves that these same paths have compatible actual
finite centers at every positive center length. Consequently:

    At every initial width n>=2L+1, an actual finite Q source
    has first S entry exactly at time three.                 (1)

In particular this applies to every member of the infinite positive
family k=360j+9, j>=0. The previous general construction supplied only
width 2L+2. The sources here include the shorter width 2L+1 and every
larger width. Equation (1) is an existence theorem, not a uniform upper
bound on the entry delays of other sources. It does not assert global
minimal width: base 1535 has a different source already at width 2L.
It gives no infinite finite-seed orbit or ordinary Lychrel number.

Put h=3*2^(k-2). Then b=4h-1 and m=(b-1)/2=2h-1. Digits below are
written from low to high. A^r denotes r consecutive copies of digit A.
The prescribed terminal stacks, in chronological row order, are

    even k: (0,0,0,0,h+k), (0,1,1,0,0), (0,0,1,1,1);
    odd k:  (0,1,1,1,3h+k), (1,0,1,1,1), (0,0,1,1,1).

These stacks are proved for unbounded k in the frozen theorem. Their
actual prefix paths, modular positivity argument, and distinct-source
flags are explicit bound premises of this package.

## 2. A finite-center transduction with both carry fronts fixed

For q=(a,d,e,f,p) and a center digit word C, add C to its reversal with
incoming carry a and require outgoing carry d. Add that result to its
reversal with incoming carry e and require outgoing carry f. Append
pending digit p at the high end. This is exactly the central output of
the prescribed row. It follows by concatenating the raw addition columns
and agrees with the frozen pair and middle-digit closure equations.
The pending digit is appended only after the second addition, and then
participates in the next row. Thus the three row closures are compatible
in time, not separate choices of unrelated centers.

For one source digit, choose z=h-1 for even k and z=3h-1 for odd k.
The three consecutive output centers are respectively

    even: [4h-4,h+k],
          [2h+2k-4,2h+2k-5,0],
          [4k-5,8k-17,4k-6,1];

    odd:  [0,3h+k],
          [2h+2k+3,2h+2k+3,1],
          [4k+11,8k+15,4k+10,1].

All six addition passes have exactly the stated incoming and outgoing
carries. Digit legality follows on the larger linear parameter domains

    even: k>=4, h>=2k+4;
    odd:  k>=5, h>=2k+5.                                  (2)

The actual exponential h satisfies these inequalities at k=4 or k=5,
and doubling h preserves each inequality when k increases. Thus (2)
is an unbounded sufficient condition, not a finite control range.

An empty source center fails for this prescribed stack. At odd k the
first row already has unequal first carries 0 and 1. At even k the first
row closes to middle T=h+k, but the second row's first middle digit
would be 2T-b=2k-2h+1<0. This minimum of one center digit concerns the
specified carry stack only, not every possible source prefix or path.

## 3. Exact classification of the one-digit centers for this stack

The complete accepted intervals are

    even: h-floor((k+2)/4) <= z <= h-1;
    odd:  3h-1 <= z <= 13h/4-floor((k+11)/4).               (3)

Here h is divisible by four. We give necessity as well as sufficiency.

For even k, the first row requires 0<=z<=h-1 and emits [4z,h+k]. Set
x=4z+h+k. The second row's first addition must exit with carry one, so
x>=b; writing u=x-b, its first digits are u,u+1. Its second addition
must exit with carry zero, so it emits [v,v-1,0], where

    v=2u+2=8z-6h+2k+4

is an even digit. In the third row, the first middle carry is
A=floor((2v-2)/b). If v<=2h-2, then A=0 and the second outside sum
2v+A plus at most one inward carry is strictly below b. The prescribed
last high carry one is impossible. If v>=2h, it is forced: 2v+A>=b.
All other first and second digits are legal under (2), including the
upper value z=h-1. Therefore v>=2h is the remaining condition, equivalent
to z>=h-floor((k+2)/4). This proves the even interval in (3).

For odd k, the first row forces z=3h-1+s, 0<=s<=h-1, and emits
[4s,3h+k]. Put x=4s+3h+k. To exit the second row's first addition with
carry zero, x must be at most b-2, or 4s<=h-k-3. Its second addition
then emits [w,w,1], where

    w=8s+2h+2k+3.

In the third row the first middle carry is one. Its high first digit
is w+2, so its exact domain is w+2<b. Since w is odd, this is equivalent
to 4s<=h-k-4, stronger than the previous condition. The second outside
sum is 2w+3>=b and remains below 2b even after its possible extra carry,
so the prescribed final carry one holds. This gives
s<=floor((h-k-4)/4), which is the odd upper endpoint in (3).
The selected one-digit centers in Section 2 lie in these intervals.

## 4. All longer centers

For every integer r>=0 use a center of length r+2:

    even k: [m, 0^r, 0];
    odd k:  [2m, (2m)^r, m+1].                            (4)

Their first images are [4h-2,0^r,4h-2,h+k] and
[1,(4h-2)^r,1,3h+k]. The small r cases overlap at the middle and must
be retained separately. The certificate stores every raw affine digit
and carry for r=0..10, as well as the one-digit case.

For even k and r>=4 the next two images are

    [2h+2k-1,4h-2,1,0^(r-3),1,4h-2,2h+2k-2,0],
    [4k+1,4k-3,2,3,0^(r-4),3,1,4k-4,4k+1,1].

For odd k and r>=3 they are

    [2h+2k+6,2,4h-3,(4h-2)^(r-2),2,2h+2k+5,1],
    [4k+16,4k+17,2,4h-3,(4h-2)^(r-3),2,4k+16,4k+16,1].

For example, the r=0 final words are

    even: [4k+3,4k-1,4k-1,4k+3,1];
    odd:  [4k+14,4k+20,4k+20,4k+14,1],

consistent with the previous single-pair center theorem. The full short
cases are retained as affine identities; no unstated stabilization of
counts is used to extend them to larger r.

## 5. Why the symbolic certificate proves every length

Every digit is an integer affine form ah+bk+c. For a form to be
nonnegative throughout one of (2), substitute h=2k+d+s and k=k0+t,
s,t>=0. The three coefficients of s,t,1 must be nonnegative. Applying
the same test to (4h-2)-digit proves the upper digit bound. Each addition
identity is checked coefficientwise:

    low + high + incoming = output + (4h-1)*outgoing.

All carries are zero or one, with the prescribed endpoints. These checks
prove all parameters in the entire cone, beyond the actual discrete
exponential family. Choosing numerical k when producing candidate carry
bits does not enter their independent verification.

For the r=10 case, insert extra copies at digit index p=6. In each of
the six addition passes, the input has one constant central run that
contains insertion positions p and n-p. Inserting copies at either
position yields the same word. Hence insertion commutes with reversal.
The output has the corresponding constant run. The saved column has
fixed incoming and outgoing carry c and satisfies

    2*input_digit+c = output_digit+b*c.

Any number of inserted columns therefore preserves the carry passed to
the remaining suffix. Output insertion stays at index six, even when
pending p is appended at the high end. The output symbol of each loop
is the input symbol of the following loop, so the insertion propagates
through all six additions and all three row boundaries. This is an
induction on arbitrary extra length, not a check of finitely many large
r values. The r=0..9 affine cases and this pumping proof cover all r>=0.

Now split each exterior pair of W3 into low digit min(pair,b-1) and its
complementary high digit, and insert the chosen center from Section 2
or (4). The three actual maps exist by their full carry paths and center
identities. Their exterior words are W3,W2,P,S, so first S entry is exactly
three. This proves (1) at every width n>=2L+1.

## 6. Failed approaches, controls, and exact scope

The analogous odd-k construction with zeros inside its first pair fails:
after that pair, the complete next zero-pair frontier is empty. Repeated
maximum digits, rather than zeros, supply the required inward first carry.
Starting from the one-digit witness and merely appending zeros or maximum
digits also fails in tested lengths two through ten. Formula (4) changes
the boundary digits as well as the repeated interior.

A separate finite scout iterated the small center left after the previous
r=0 construction for exponents 4..64, with a cap of 1,000 maps. It found
exact lifetimes 21,71,432,324 for k=4,5,6,7 and 82 for k=9; the other
sampled cases reached the cap. These are inner Q center lifetimes only.
They prove neither infinite survival in capped cases nor the lifetime of
the full exterior trajectory after its S prefix changes. In particular,
closing three maps is not a claim of automatic infinite repetition.

The independent checker imports no new producer arithmetic. It checks
24 affine cases and twelve fixed-carry loops, exhaustively classifies all
one-digit centers for exponents 4..10, and replays fifteen literal sources
in bases 767,1535,3071 with center lengths 1,2,3,12,17. The producer uses
integer Q arithmetic; the checker uses frozen independent digit-array
addition and checks every exterior prefix and central suffix. The local
one-digit controls do not require stationary positivity, while lifting
them to a root word uses precisely the positivity hypothesis in (1).

```sh
python3 scripts/certify_odd_late_center_words.py
python3 scripts/validate_odd_late_center_words.py
python3 -m unittest tests.test_odd_late_center_words -v
```

The frozen predecessor is results/realization_checkpoint_verification.json,
SHA-256 2e2033642ad66f331ac90f3a52cf64696772d9a07ff640628d9373270e5234aa.
All 3,480 non-overview bindings are preserved. Every package file is new.
