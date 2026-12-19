# An explicit infinite family in every power-of-two base

For every base \(b=2^r\), where \(r\ge1\), the construction below gives
infinitely many integers whose reverse-and-add trajectories never reach a
palindrome. It proves the statement uniformly in the base; checking a finite
list of bases is not the argument. The construction specializes to the known
binary family and the base-four family reproduced in
[Reference proofs](reference-proofs.md).

**No claim of mathematical novelty is made.** This note records a complete
derivation of the common structure recovered during the project's experiments.
The binary case is already covered by the Brockhaus/Radcliffe references
below. Equivalence with all published parametrizations of power-of-two
constructions has not been exhaustively investigated. This theorem does not
establish a decimal Lychrel number.

## 1. Definitions and theorem

Write \(R_b(n)\) for the integer obtained by reversing the canonical
base-\(b\) digits of \(n\), and \(T_b(n)=n+R_b(n)\). Leading zeros created
by reversal do not change its integer value.

All digit words below are written most significant digit first. Brackets
separate individual digits when their values are expressions. A power on a
digit word denotes repetition; powers in algebraic expressions retain their
ordinary numerical meaning. In particular, the word `10` consists of the
digits one and zero in the chosen base.

**Theorem.** Let \(b=2^r\) with \(r\ge1\), and let \(k\ge2\). The word

\[
A_k=10\,(b-1)^k\,[b-2,b-1]\,0^{k+1}
\]

is a Lychrel number in base \(b\). Its trajectory reaches \(A_{k+1}\)
after exactly \(2r+2\) displayed steps, through the nonpalindromic phases
specified below. Consequently there are infinitely many Lychrel numbers in
each such base.

The step count describes this construction's return to its growing family.
It is not a claim that \(2r+2\) is the smallest possible description period,
and it does not describe an integer cycle. The values strictly increase.

## 2. The complete phase words

Put \(h=b/2\). Define

\[
\begin{aligned}
P_{k,t}
&=[t,t]\,0^{k-1}\,[b-t,b-1-2t,b-1-t]\,(b-1)^{k-1}\,[t-1,t],\\
H_k
&=[h,h]\,0^{k-1}\,[h-1,b-1,h-1]\,(b-1)^{k-1}\,[h-1,h],\\
D_k
&=10\,(b-1)^{k+1}\,[b-2,b-1]\,0^{k+1},\\
Q_{k,t}
&=[t,t]\,0^{k-1}\,[b-t]\,(b-1-t)^3\,(b-1)^{k-1}\,[t-1,t].
\end{aligned}
\]

The \(P\) phases use \(t=1,2,4,\ldots,b/4\), and the \(Q\) phases
use \(t=1,2,4,\ldots,b/2\). The entire \(P\) chain is omitted when
\(b=2\). The ordered trajectory is

\[
A_k\to P_{k,1}\to P_{k,2}\to\cdots\to P_{k,b/4}
\to H_k\to D_k\to Q_{k,1}\to Q_{k,2}\to\cdots
\to Q_{k,b/2}\to A_{k+1}.
\]

For \(b=2\), this means simply
\(A_k\to H_k\to D_k\to Q_{k,1}\to A_{k+1}\).

All these are valid canonical digit words. In the \(P\) range,
\(b-1-2t\ge b/2-1\ge1\); all other displayed digits also lie between
zero and \(b-1\). The \(Q\) range allows \(b-1-t\ge0\), and \(h-1\)
is nonnegative. Every leading digit is positive. Every repeated run has
positive length because \(k\ge2\).

There are \(r-1\) phases of type \(P\), \(r\) phases of type \(Q\),
and the three phases \(A,H,D\). The total number of phases, and hence
transitions to the next \(A\), is \(2r+2\).

## 3. Compact algebra for all phases

Fix the base and put \(q=b^k\) and \(C=b+1\). Introduce the following
five polynomials:

\[
\begin{aligned}
X(q)&=C\bigl(b^3q^2-bCq+1\bigr),\\
E(q)&=C\bigl(b^3q-b\bigr),\\
J(q)&=b(b^2-1)q,\\
Y(q)&=C\bigl(b^4q^2-b(b^2+1)q+1\bigr),\\
F(q)&=C\bigl(b^4q-b\bigr).
\end{aligned}
\]

The exact values and reversals are:

| Phase | Integer value | Reversal value |
| --- | --- | --- |
| \(A_k\) | \(C(b^3q^2-bq)\) | \((b^2-1)(b^2q-1)\) |
| \(P_{k,t}\) | \(tX+E\) | \(tX\) |
| \(H_k\) | \(hX+E\) | \(hX+J\) |
| \(D_k\) | \(C(b^4q^2-bq)\) | \((b^2-1)(b^3q-1)\) |
| \(Q_{k,t}\) | \(tY+F\) | \(tY\) |

These expressions follow from fixed-width place values, as derived next.
In particular, the exceptional \(J\) term is essential: simply continuing
the ordinary \(P\)-phase reversal formula across the carry boundary would
give a wrong transition.

### 3.1. Values and reversals of A and D

The value of the repeated maximum digit \((b-1)^k\) is \(q-1\).
The two-digit suffix \([b-2,b-1]\) has value \(b^2-b-1\). Thus the
stem of \(A_k\), before its final zeros, has value

\[
\begin{aligned}
\bigl(bq+(q-1)\bigr)b^2+(b^2-b-1)
&=(Cq-1)b^2+b^2-b-1\\
&=C(b^2q-1).
\end{aligned}
\]

Appending \(k+1\) zeros multiplies by \(bq\), giving
\(A_k=C(b^3q^2-bq)\).

On reversal, the final zeros disappear numerically. The word begins with
\([b-1,b-2]\), whose value is \(b^2-2\), followed by \((b-1)^k\)
and `01`. Consequently

\[
R_b(A_k)=\bigl((b^2-2)q+(q-1)\bigr)b^2+1
=(b^2-1)(b^2q-1).
\]

For \(D_k\), the maximum-digit run has value \(bq-1\), while the final
zero run still has length \(k+1\). The same calculation gives

\[
D_k=C(b^4q^2-bq),\qquad
R_b(D_k)=(b^2-1)(b^3q-1).
\]

### 3.2. Derivation of the P phases

Write \(s=q/b=b^{k-1}\). A run of \(k-1\) zeros has place-value factor
\(s\), and a run of \(k-1\) maximum digits has value \(s-1\).
The middle three digits of \(P_{k,t}\) have value

\[
\begin{aligned}
M_P
&=(b-t)b^2+(b-1-2t)b+(b-1-t)\\
&=b^2C-tC^2-1.
\end{aligned}
\]

Its two leading digits have value \(tC\); its two final digits have
value \(tC-b\). Concatenating all blocks therefore gives

\[
\begin{aligned}
P_{k,t}
&=\left(\left(tCs\,b^3+M_P\right)s+(s-1)\right)b^2+tC-b\\
&=tCb^3q^2+bq(b^2C-tC^2)+tC-bC\\
&=tX+E.
\end{aligned}
\]

The reversed middle three digits have value

\[
M_P^{\mathrm{rev}}
=(b-1-t)b^2+(b-1-2t)b+(b-t)=b^3-tC^2.
\]

The reversed word starts with \([t,t-1]\), of value \(tC-1\),
and ends with \([t,t]\). Keeping the zero run's full width gives

\[
\begin{aligned}
R_b(P_{k,t})
&=\left(\left((tC-1)s+(s-1)\right)b^3+M_P^{\mathrm{rev}}\right)sb^2+tC\\
&=tCb^3q^2-tC^2bq+tC=tX.
\end{aligned}
\]

### 3.3. The carry-boundary phase H

The polynomial \(tX+E\) may be evaluated at \(t=h=b/2\), although the
displayed \(P\) word then contains a negative middle digit. Its central
triple becomes \([h,-1,h-1]\). This is only a temporary signed-digit
expression used for algebra, not a valid base-\(b\) numeral.

Normalizing that triple preserves its value:

\[
hb^2-b+(h-1)=(h-1)b^2+(b-1)b+(h-1).
\]

The resulting valid triple \([h-1,b-1,h-1]\) is exactly the center of
\(H_k\). Hence \(H_k=hX+E\).

Reversal requires a correction. The reversed temporary signed triple is
\([h-1,-1,h]\), whereas the reversed normalized triple is
\([h-1,b-1,h-1]\). The latter has larger value by

\[
\bigl((b-1)-(-1)\bigr)b+\bigl((h-1)-h\bigr)=b^2-1.
\]

There are \(k-1\) zeros and two final digits after that triple in the
reversed full word. Its place-value multiplier is therefore
\(b^{k+1}=bq\). This proves the exact correction

\[
R_b(H_k)=hX+bq(b^2-1)=hX+J.
\]

### 3.4. Derivation of the Q phases

The central four digits of \(Q_{k,t}\) have value

\[
\begin{aligned}
M_Q
&=(b-t)b^3+(b-1-t)(b^2+b+1)\\
&=b^3C-tC(b^2+1)-1.
\end{aligned}
\]

In reversed order their value is

\[
M_Q^{\mathrm{rev}}
=(b-1-t)(b^3+b^2+b)+(b-t)
=b^4-tC(b^2+1).
\]

The outer blocks are the same as those of \(P\). Replacing the central
width three by width four in the preceding concatenations gives

\[
\begin{aligned}
Q_{k,t}
&=\left(\left(tCs\,b^4+M_Q\right)s+(s-1)\right)b^2+tC-b\\
&=tCb^4q^2+bq\bigl(b^3C-tC(b^2+1)\bigr)+tC-bC\\
&=tY+F,\\
R_b(Q_{k,t})
&=\left(\left((tC-1)s+(s-1)\right)b^4+M_Q^{\mathrm{rev}}\right)sb^2+tC\\
&=tCb^4q^2-tCb(b^2+1)q+tC=tY.
\end{aligned}
\]

## 4. Every transition is an identity

The initial transition follows by collecting terms:

\[
\begin{aligned}
A_k+R_b(A_k)
&=C\bigl(b^3q^2+(b^3-b^2-b)q+1-b\bigr)\\
&=X+E.
\end{aligned}
\]

For \(b\ge4\), this is \(P_{k,1}\). For \(b=2\), \(h=1\), so it
is already \(H_k\); no invalid \(P\) word is needed in the binary orbit.

For every allowed \(P\) phase,

\[
P_{k,t}+R_b(P_{k,t})=2tX+E.
\]

When \(t<b/4\), this equals \(P_{k,2t}\). At \(t=b/4\), it equals
\(hX+E=H_k\). The next sum is

\[
\begin{aligned}
H_k+R_b(H_k)
&=bX+E+J\\
&=C\bigl(b^4q^2-b^2Cq+b+b^3q-b+b(b-1)q\bigr)\\
&=C(b^4q^2-bq)=D_k.
\end{aligned}
\]

For the transition out of \(D\),

\[
\begin{aligned}
D_k+R_b(D_k)
&=C\bigl(b^4q^2+(b^4-b^3-b)q+1-b\bigr)\\
&=Y+F=Q_{k,1}.
\end{aligned}
\]

The \(Q\) phases obey the same doubling mechanism:

\[
Q_{k,t}+R_b(Q_{k,t})=2tY+F.
\]

For \(t<b/2\), the result is \(Q_{k,2t}\). At \(t=b/2\),

\[
\begin{aligned}
Q_{k,b/2}+R_b(Q_{k,b/2})
&=bY+F\\
&=C(b^5q^2-b^2q)\\
&=C\bigl(b^3(bq)^2-b(bq)\bigr)=A_{k+1}.
\end{aligned}
\]

The last equality uses \(b^{k+1}=bq\). Since \(b\) is a power of two,
successive doublings from \(t=1\) reach both required boundaries exactly.
This is the precise point at which the power-of-two restriction enters the
closure proof; a generic even base does not have these doubling chains.

## 5. No phase can be a palindrome

The displayed words supply a direct proof independent of coefficient bounds:

- \(A_k\) and \(D_k\) start with `1` and end with `0`.
- Every \(P_{k,t}\) and \(Q_{k,t}\) begins with \([t,t]\) and ends
  with \([t-1,t]\). Their second and penultimate digits differ.
- \(H_k\) begins with \([h,h]\) and ends with \([h-1,h]\), so the
  same comparison applies.

These inequalities hold for all allowed \(b,k,t\), including \(b=2\).
Adjacent equal digits at boundaries of displayed blocks do not change the
actual digit positions and do not affect the argument.

Starting at any \(A_k\), the identities in Section 4 traverse only these
nonpalindromic phases and then enter \(A_{k+1}\). Induction applies for
arbitrarily many cycles, proving the theorem. The same argument shows that
every listed intermediate phase is also a Lychrel number in its base.

Finally, \(A_k\) has exactly \(2k+5\) digits, so the \(A_k\) are
distinct as \(k\) varies. This proves infinitude. A complete cycle adds
two digits: \(A,P,H\) have length \(2k+5\), \(D,Q\) have length
\(2k+6\), and \(A_{k+1}\) has length \(2k+7\).

## 6. Relation to the previously documented families

In base two, using the names in [Reference proofs, Section 1](reference-proofs.md),
this note's phases are

\[
(A_k,H_k,D_k,Q_{k,1})
=(C_k^{\rm binary},D_k^{\rm binary},A_{k+1}^{\rm binary},B_{k+1}^{\rm binary}).
\]

For example, \(k=2\) gives the exact decimal values

```text
360 -> 405 -> 744 -> 837 -> 1488
```

The last value is this note's \(A_3\). The known binary seed 22 enters at
360 after six steps; its finite prefix is checked separately in the existing
binary proof. The theorem here starts directly at \(A_k\) and does not
require that prefix.

In base four, put \(k=m+2\). The six phases become exactly the
\(A_m,B_m,C_m,D_m,E_m,F_m\) family of
[Reference proofs, Section 2](reference-proofs.md), in the same order.
Here \(A_2=81600\) in decimal, with base-four numeral `103323000`.
The smaller seed 318 enters this family after eight steps. This is distinct
from asserting equivalence with David Seal's longer base-four representative;
such an identification requires its own comparison.

## 7. Executable construction and independent checks

[`lychrelf/powers.py`](../lychrelf/powers.py) exposes:

- `power_of_two_phases(base, min_k=2)`: canonical affine RLE templates with
  \(k=\text{min\_k}+m\), \(m\ge0\).
- `power_of_two_seed(base, k=2)`: the integer \(A_k\).
- `power_of_two_family(base, k=2)`: the complete phase words, stored least
  significant digit first for compatibility with the arithmetic engine.
- `verify_power_of_two_family(base, min_k=2)`: a per-base exact symbolic
  certificate, with construction metadata and a link to this proof.

The canonical RLE conversion merges adjacent equal digits by adding both
initial lengths and growth slopes. It does not fit templates from sampled
trajectories. All original run lengths are at least one throughout the
parameter range, including the binary special case.

An example direct call is:

```python
from lychrelf.powers import verify_power_of_two_family

certificate = verify_power_of_two_family(16)
assert certificate["status"] == "verified_symbolic_family"
assert certificate["period"] == 10
```

The exact checker expands each full numeral and its reversal independently
as rational-coefficient polynomials and checks every transition coefficient.
It also checks nonpalindromicity from the canonical run templates. Its output
remains a family-only certificate; it does not claim that an arbitrary
different seed reaches the family, and it is not a formal theorem-prover kernel.

[`tests/test_powers.py`](../tests/test_powers.py) compares the displayed
formulas, reversed integer values, and every transition with the independent
digit engine for bases \(2\) through \(512\), restricted to powers of two,
and for \(k=2,3,5\). It also checks exact symbolic certificates through base
256 with two parameter origins and verifies the binary specialization. Those
tests check the implementation; Sections 1–5 supply the proof for all allowed
bases and parameters.

## References and scope

- Klaus Brockhaus, binary reverse-and-add proof in
  [OEIS A058042 supporting material](https://oeis.org/A058042/a058042.txt).
- David Radcliffe, [binary reverse-and-add construction for 22](https://radcliffe.dev/pdf/binary-reverse-add-22.pdf).
- [Reference proofs and reproduced constructions](reference-proofs.md), for
  the project's explicit binary and base-four parametrizations and source caveats.
- [The symbolic verification method](symbolic-method.md), for the general
  distinction between a sampled pattern, a family certificate, and a complete
  seed proof.

The power-of-two theorem resolves the stated family in those bases. It makes
no claim about every candidate in a given base, minimality of these seeds,
classification of all families, or the decimal existence problem.
