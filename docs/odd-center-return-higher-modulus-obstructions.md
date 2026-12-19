# What larger moduli and finite outer windows can determine

This note gives three new exact results for retained-width auxiliary Q.
First, the modulus b^2-1 admits a closed affine recurrence, but it gives
exactly the existing D4 target permutation and no additional target
exclusions. Second, a single residue modulo b^k-1 or b^k+1 cannot
determine the next Q residue in general once k>=3, even if retained
width is supplied. Third, no fixed finite outer digit window determines
the next outer radial symbol on all defined Q inputs, even when width
and the full residue modulo b^2-1 are supplied.

The last two results are obstructions to unrestricted quotient models.
They do not rule out stronger invariants on the particular K3 family,
augmented states, or a five-pair mismatch theorem proved using additional
carry information.

## 1. The complete parity recurrence modulo b^2-1

Put D=b^2-1. Since b is a unit modulo D and b^(-1)=b,
fixed-width reversal satisfies, for every retained n-digit integer x,

    R_n(x)=b^(n-1)x modulo D.

Every defined Q step therefore obeys

    Q(x,n)=4x+1                         if n is odd,
    Q(x,n)=2(b+1)x+1                    if n is even, modulo D.   (1)

The second formula uses (b+1)^2=2(b+1) modulo D. In particular,
two consecutive defined steps starting at odd width act by

    F(x)=A*x+C, A=8(b+1), C=2b+3 modulo D.                       (2)

This is an exact closed quotient. It handles leading retained zeros
without changing formulas. The coefficients need not be invertible.

## 2. Exact padding determines the shell residue modulo D

Assume b=2m+1 with m odd, and that the D4 structural and exact-padding
hypotheses hold. The critical-root argument from the
[arithmetic review](odd-center-return-arithmetic-review.md) gives
gcd(3,m)=1 and sigma=sum S_j=0 modulo b-1.

Let S have L radial pairs and define

    h=sum_(j=0)^(L-1) S_j*b^j, r=b^L modulo D.

When the retained center width is odd, both digits in each exterior
opposite pair have the same power of b modulo D. Hence every legal
splitting of S[c] has residue h+r*c modulo D. This assertion is specific
to odd center width; for even width the split can matter.

Apply the two-step padding identity to a width-three zero center.
Both inner Q steps are defined, so exact padding permits the comparison
of F(h) with h+r*F(0). Equation (2) yields

    (A-1)h+C(1-r)=0 modulo D.

Set E=h+r-1. Substitution gives

    (A-1)E+(A-1+C)(1-r)=0 modulo D.

Here A-1+C=10(b+1), while 1-r is divisible by b-1. Thus
(A-1)E=0 modulo D. Also h=0 and r=1 modulo b-1, so write
E=(b-1)e. Cancellation in the integer divisibility statement gives

    (b+1) divides (A-1)e.

As A-1=-1 modulo b+1, e is divisible by b+1. Consequently

    h+b^L=1 modulo b^2-1.                                      (3)

This proof handles the common factor two of b-1 and b+1; merely
combining congruences modulo those two factors would be insufficient.

## 3. The larger modulus gives exactly the same D4 target

The three-digit kernel is q_T=1+2T(b+1). On the residue class
x=1+(b+1)u, the two-step map (2) is

    u -> 16u+10 modulo b-1.

After L such steps, put a=16^L and G=1+16+...+16^(L-1). The source
kernel therefore has final residue

    1+(b+1)(2aT+10G) modulo D.

By (3), the proposed padded target has residue

    S[q_U]=h+b^L*q_U=1+2U(b+1) modulo D.

Equality of these D residues is equivalent to

    U=aT+5G modulo m,
    U=aT+(a-1)/3 modulo m.                                     (4)

The last expression can use the integer quotient (16^L-1)/3 or the
modular inverse of three. It is exactly the previously established
permutation. Thus b^2-1 supplies a stronger shell identity but no
additional target or cycle exclusion for the D4 kernel graph. Any
divisor of b^2-1 is likewise unable to improve this constraint.

This conclusion concerns the fixed-width-three D4 graph. It does not
claim that an even-width D5 exterior has a split-independent residue
modulo D.

## 4. A single higher-modulus residue does not close generic Q

For any base b>=2 and k>=3, put n=2k+2. The following pairs have
the same retained width and the same residue modulo the stated M:

| Modulus | x | y | y-x |
| --- | --- | --- | --- |
| M=b^k-1 | b | b^k+b-1 | M |
| M=b^k+1 | b-1 | b^k+b | M |

The nonzero digit positions of each input and its n-digit reversal
are disjoint. Their first sums therefore have no carries and remain
within width n. Those sums are palindromes, giving

    Q(x,n)=2(x+R_n(x))+1,
    Q(y,n)=2(y+R_n(y))+1.

Direct reversal of the sparse digits yields

    Q(y,n)-Q(x,n)=+2b^(n-2)(b^2-1) modulo b^k-1,
    Q(y,n)-Q(x,n)=-2b^(n-2)(b^2-1) modulo b^k+1.                 (5)

Both residues are nonzero: b is a unit modulo M and, for k>=3,
M>2(b^2-1). Thus two defined inputs with identical residue and width
can have different output residues. No function of only x modulo M
and retained width can represent Q on its whole domain.

The plus case also works for k=2: 2(b^2-1)=-4 modulo b^2+1,
which is nonzero for b>=2. The k=2 minus case is exactly the closed
quotient from Section 1.

There is a related maximality statement for scalar reversal itself.
If R_2(x)=c*x modulo M holds for every two-digit x, then x=1 forces
c=b, and x=b forces 1=b^2 modulo M. Therefore M divides b^2-1.
Genuine higher moduli require more than the scalar-reversal mechanism.

These counterexamples use generic retained-width inputs, not kernels
known to lie on an actual K3 trajectory. They prohibit an unrestricted
one-residue recurrence; they leave restricted-orbit improvements open.

## 5. No fixed outer window determines the next radial symbol

Fix any odd base b=2m+1, m>=1, and any window length p>=1. Use
retained width n=2p+1 and the following low-first input digit words:

    X_c=[0 repeated p times, c, m repeated p times], c in {0,m}.

Both inputs have precisely the same p exterior digit pairs and radial
symbols, all equal to m. Their first sums are

    V_c=[m repeated p times, 2c, m repeated p times].

No first-addition carry occurs, so both Q maps are defined. The second
addition starts with one. Through the low p columns, each sum is
2m+1=b, so every output digit is zero and the carry remains one.
At the middle column, c=0 gives total one and kills that carry,
whereas c=m gives total 4m+1=2b-1 and retains it. The complete
retained output words are therefore

    Q(X_0)=[0^p, 1, (b-1)^p, 0],
    Q(X_m)=[0^p, b-1, 0^p, 1].                               (6)

Their first output radial symbols are respectively zero and one.
Thus arbitrarily large, identical outer input windows can produce
different outermost output radial symbols, even with both steps
defined. Both inputs have a nonzero initial leading digit; the zero
leading output in the first case is retained by the auxiliary system.
Also X_m-X_0=m*b^p, so these two inputs already agree modulo m
and have the same previously established width-normalized invariant.

There is a stronger version that preserves the full residue modulo
D=b^2-1. Increase the retained center width to three and set

    Y_c=[0^p, digits_3(c), m^p], c in {0,D}, width 2p+3.

Their difference as integers is D*b^p, so they have the same residue
modulo D as well as identical p exterior digit pairs and width. Their
first sums are

    V_0=[m^p,0,0,0,m^p],
    V_D=[m^p,b-1,b-2,0,m+1,m^(p-1)].

In the second word, the first high-side exterior column absorbs the
inner first-addition carry, since m+1<=b-1. Both Q maps are defined.
Following the second carries gives the exact output words

    Q(Y_0)=[0^p,1,0,0,(b-1)^p,0],
    Q(Y_D)=[0^(p-1),1,0,b-3,0,1,0^(p-1),1].                    (7)

Their first radial symbols are zero versus one when p>=2, and zero
versus two when p=1. Thus even the combined datum consisting of a
fixed exterior window, retained width, and x modulo b^2-1 fails to
determine the next exterior window on all defined inputs.

An exterior transducer may represent both outcomes by carrying the
unknown interior carry as state. The counterexample does not invalidate
such a necessary relation. It shows why identifying an observed short
outer mismatch with a deterministic universal window rule requires
additional proof about which interior carry is reachable from K3.

## Verification and boundaries

The [independent checker](../scripts/verify_odd_center_return_higher_modulus_obstructions.py)
tests the parity recurrence on complete small retained-word domains,
the shell congruence and D4 equivalence arithmetically, the explicit
higher-modulus counterexamples, and both full output words in (6).
It also verifies the equal-residue counterexamples and output words
in (7).
Its [report](../results/odd_center_return_higher_modulus_obstructions.json)
separates these bounded controls from the proofs above. No historical
producer, root census, or inverse-prefix product is replayed.

This note provides exact limitations and a new shell congruence. It
does not prove universal five-pair mismatch, return-graph acyclicity,
auxiliary termination, or an ordinary Lychrel construction.
