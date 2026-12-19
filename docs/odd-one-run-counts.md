# Counting ordinary Lychrel numbers by length in bases 13 and 197

Let L_b(D) count **all** ordinary D-digit base-b positive integers
that never reach a palindrome, including the initial test. The
[base-13](base13-one-run.md) and [base-197](base197-one-run.md)
constructions imply

    L_13(D)  = Ω(27.867^(D/2)),
    L_197(D) = Ω(429.864^(D/2)).

Equivalently, up to X the respective lower bounds are Ω(X^a)
with a=log(27.867)/(2 log(13)) and log(429.864)/(2 log(197)),
approximately 0.648637 and 0.573844. Take the longest complete
digit length below X. The result counts distinct integers, including
predecessors merging onto the same orbit. It gives neither a positive
proportion nor an upper bound.

## 1. Independent choices already inside the middle

Use AX at j=0 in base 13 and the shortest route to middle digit 28
in base 197. Write w for their flank widths 55 and 189. Every
phase-zero word has two width-w ends and k middle digits. The middle
digits in consecutive phases are 8,4,8,4 in the first case and
28,56,112 in the second. The first overflow is at step three in
base 13 or step two in base 197, numbering steps from one.

Allow every disjoint pair in the phase-zero middle to be replaced
independently by any ordered pair with one of these sums. Leave a
lone center digit unchanged.

| Base | Original sum | Alternative | Number of splits in total |
| --- | ---: | ---: | ---: |
| 13 | 16 | 13 | 9+12 = 21 |
| 197 | 56 | 154 | 57+155 = 212 |

All these words are Lychrel. To see this, let E be the number with
a 1 at both positions of each pair where the sum changed and zeros
elsewhere. E is symmetric within the original width n=2w+k. In
base 13 the first sum changes by -3E and the second by -6E. The
affected digits are 4-3 and 8-6, so the displayed changes really
are digitwise, with no borrows. In base 197 the first sum changes
by 98E, giving 56+98=154 in the affected positions. In both bases,
the sum at the first overflow now differs by

    ±(b-1)E.

In low-first order, (b-1)E has signed digits e_(i-1)-e_i over n+1
places, where e_i are the digits of E extended by zero outside
[0,n-1]. This difference is antisymmetric about the new center and
lies in {-1,0,1}. Its support fits exactly within the enlarged
middle, whose reference digit is 4 or 112. Hence no carry or borrow
spoils the antisymmetry. The next reverse-and-add cancels the entire
change. Every modified intermediate still has the original fixed
opposite mismatch in its outer digits. Thus the trajectories merge
after at most four or three maps respectively.

## 2. More numerous predecessors

Count words starting a few phases earlier. All changes will stay
strictly inside the growing middle. The following choices end at
the phase-zero sum condition just proved.

| Base | Starting phase | Middle digits used as inputs | Overflow bits | Target sums |
| --- | ---: | --- | --- | --- |
| 13 | 6 | 8,4,8,4 | 0101 | 13,16 |
| 197 | 3 | 28,56,112 | 101 | 56,154 |

At the indicated starting phase the reference has D=2w+k+1 digits.
For D>=2w+4 put m=floor(D/2)-w-2. Use m opposed pairs at depths
w+1 through w+m from the two ends, depth zero outermost. This leaves
one pair of middle digits outside the changes, and at least two middle
digits between them. At later phases the middle is at least as long.
All cuts are inside the stable constant region of the reference.

A vertex consists of one triple (c,h,z) per step, the low incoming
carry, high outgoing carry, and pending high digit. Use z=-1 if
the step does not overflow. The initial and final vertex S has
c=h=e for each step, with e=floor(2d/b) for its input digit d,
and z=2d-(b-1)e on overflows. Given the current opposite sum r,
the layer equations for that step are

    (C,x) = divmod(r+c,b),
    y = r+H-b h,       H in {0,1}, 0 <= y < b.

If z=-1, send x+y to the next step and record (C,H,-1).
Otherwise send x+z and record (C,H,y). Take each input sum r_0
from 0 through 2b-2 and keep the row only if the final emitted
sum belongs to the selected target set. Give the transition weight

    min(r_0+1, 2b-1-r_0),

the number of ordered splits. Add weights on parallel transitions.
Let A be this nonnegative integer matrix on all vertices reachable
from S.

A length-m closed walk at S can replace those m layers of the
reference. The incoming and outgoing carries and delayed digits match
on **both** cuts, so every exterior and central column outside the
replaced layers can be copied unchanged. In particular the canonical
length changes and the nonpalindrome witnesses are preserved throughout.
After the prescribed steps the result meets Section 1 at phase zero
with middle length k+3.

The weighted walk count has no multiplicity from different carry
guesses for the same word. Given the initial digit pairs, the
low carries propagate inward from the outer cut, the high carries
outward from the inner cut. The initial pending digit is fixed.
This determines the first addition and all its output pairs.
Induction determines all remaining additions. Hence distinct
split-labelled closed walks give distinct starting integers. Thus

    L_b(D) >= (A^m)[S,S].

## 3. A finite certificate for all large lengths

Let u be the coordinate vector at S and v=A^N u. The [integer
verifier](../scripts/verify_odd_one_run_counts.py) constructs A
directly from the preceding equations and checks v_S>0 and
1000 A v >= R v in **every coordinate**.
For each source it also starts at the allowed final sums and solves
the rows in reverse order. It compares the complete multisets of
destinations and input sums, before applying the split weights.

| b | Vertices | Nonzero entries | N | Positive coordinates of v | R |
| --- | ---: | ---: | ---: | ---: | ---: |
| 13 | 4,962 | 17,700 | 150 | 2,509 | 27,867 |
| 197 | 72 | 288 | 32 | 48 | 429,864 |

Nonnegativity now gives the explicit bound

    L_b(D) >= v_S (R/1000)^(m-N)     for m>=N.

This proves the stated rates with no floating-point eigenvalue
assumption. The [report](../results/odd_one_run_counts.json) records
the exact v_S, minimum ratios over positive coordinates, and initial
counts. The literal controls also replay all binary sum choices
through middle length 18 and all one- and two-layer closed paths
at both width parities. They test the cut placement separately from
the unbounded argument. There is no optimality assertion over larger
transfer graphs.

```sh
python3 -B scripts/verify_odd_one_run_counts.py
```
