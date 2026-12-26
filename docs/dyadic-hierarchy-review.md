# Independent review of the dyadic carry-prefix hierarchy

**English** · [简体中文](dyadic-hierarchy-review.zh-CN.md) · [Topic index](topics.md)

## Verdict and scope

No conceptual defect was found in the
[dyadic hierarchy theorem](dyadic-hierarchy.md), its implementation, or
the stated obstruction to closing the literal affine-state/domain graph.
The review checked the nested integrality classes, their identification
with the unique root of $8b^2+29b+38$ in the 2-adic integers, the real
digit bounds, exact finite-prefix thresholds, and the graph quantifiers.

The theorem concerns one repeated carry branch across varying integer
bases. It does not prove that a fixed integer base supports the branch
indefinitely, exclude every other path or center termination, establish
a new Lychrel family, or improve the core-base density bound. Those
limitations are correctly stated in the owner document.

The new review script imports none of the owner module, producer, or
validators. It reconstructs the loop digits by undoing the column
equations, uses separate Fraction calculations for the saved domains,
and checks the algebra and root identities independently. It does not
modify any frozen artifact or enlarge a graph-search cap.

## Boundary reachability and the exact loop

The required boundary state is the third complete initial state of the
sieve, with coordinates $(b+2)/4,(b-2)/2$ and carries `10001110`.
Taking outgoing carries `00001100` gives

```math
p_0=(b-2)/16,\qquad t_0=(5b-2)/8.
```

There is no hidden loss of small legal bases in this transition. Writing
$b=2+16k$, its coordinates and digits become:

| Quantity | Value |
| --- | --- |
| Initial $p,t$ | $1+4k,8k$ |
| High and low core digits | $4k,k$ |
| Left and right z digits | $1+5k,5k$ |
| Both f digits | $1+10k$ |
| Both y digits | $2k$ |

For every integer $k\ge0$, these are integers between zero and
$b-1=1+16k$. Conversely, integrality of the low digit forces
$b=2\pmod{16}$ within the initial class. Thus the exact initial domain
is indeed $b=2\pmod{16}$, $b\ge2$.

For a subsequent `00001100` self-loop, the final paired column first
forces both y digits to be $p/2$. Undoing the preceding columns gives

```math
f=p/2+(b-1)-t,\qquad z=f/2,\qquad p'=z-p,
```

with equal left/right f and z digits, and $t'=f$. Hence

```math
p'=(-3p-2t+2b-2)/4,\qquad
t'=(p-2t+2b-2)/2.
```

This independent elimination agrees with the owner recurrence and its
complete list of eight digits. No additional unlisted integrality
condition is needed: once an integral source has integral $p'$, reducing
its numerator modulo two forces $p$ even; then $p/2,t'$ and both z
digits are integral.

If $d_n=2^{2n+4}$, changing the base by $d_n$ changes the source
coordinates by $P_n$ and $2R_n$. The next low numerator changes by
$`-3P_n-4R_n+2d_n`$, which is odd. Thus exactly one of four lifts modulo
$4d_n$ makes the next low digit integral. The classes are nested and
no branch is omitted. The odd numerator also means the low slope has
reduced denominator exactly $d_n$.

## The 2-adic eigenrow argument

The nested nonempty residue classes define a single 2-adic integer
$\beta$. Each fixed state evaluated at $\beta$ is integral in
$\mathbb Z_2$ because its defining divisibility conditions hold to
arbitrarily high precision. This is a statement about a limit of
congruences, not an assertion that $\beta$ is an ordinary integer base.

Centering at $(b-1)(2/15,8/15)$ gives the matrix

```math
A=\frac14\begin{pmatrix}-3&-2\\2&-4\end{pmatrix}.
```

The polynomial $\lambda^2+7\lambda+16$ has a unique odd 2-adic root:
the root one modulo two is simple, since its derivative is odd. There
is also an even root; the proof explicitly selects the odd one. The
row $\ell=(2,\lambda+3)$ satisfies

```math
\ell A=(\lambda/4)\ell.
```

The review checks this identity in the quotient ring obtained by
substituting $\lambda^2=-7\lambda-16$. Since $\lambda$ is odd,
$v_2(\lambda/4)=-2$. At $b=\beta$, each centered state is integral:
the centering denominators divide 15, which is a unit in
$\mathbb Z_2$. Therefore $\ell z_n$ remains integral for every $n$.
If $\ell z_0$ were nonzero, its valuation would decrease by two at
each iteration and eventually become negative. This contradiction
correctly forces $\ell z_0=0$.

Substituting the initial centered state gives

```math
(11\lambda+16)\beta+34\lambda+104=0.
```

The coefficient $11\lambda+16$ is odd, providing an additional useful
check: it is invertible in $\mathbb Z_2$ and determines a unique
$\beta$ from the selected $\lambda$. The review independently checks
this relation modulo every power $2^e$ through $e=160$ using the two
separately lifted roots.

Polynomial elimination gives

```math
(16b+104)^2-7(16b+104)(11b+34)+16(11b+34)^2
=120(8b^2+29b+38).
```

This step is an equality in the field $\mathbb Q_2$: multiplication
by the nonzero number 120 is injective, even though 120 is not a unit
in $\mathbb Z_2$. No invalid modular division by 120 is being used.
The eigenrow relation therefore implies $8\beta^2+29\beta+38=0$.

Finally, this latter polynomial has just one root modulo two and its
derivative $16b+29$ is always odd. Each root has one and only one lift
to the next power of two. Consequently the nested integrality classes
are exactly its unique roots modulo $d_n$, as claimed. The review also
enumerates all residues for exponents 1 through 10, independently of
the lifting algorithm.

For an ordinary positive integer $b$, belonging to every class would
make the positive integer $8b^2+29b+38$ divisible by every power of two,
which is impossible. Thus every fixed positive integer base eventually
fails an integrality condition. This conclusion uses exact divisibility,
not a real rotation heuristic or a distribution assumption.

## Real bounds and exact legal tails

The real quadratic form

```math
Q(u,v)=4u^2-2uv+4v^2
```

has positive leading principal minor 4 and determinant 15. It is
positive definite, with inverse matrix
$`\frac1{15}\begin{pmatrix}4&1\\1&4\end{pmatrix}`$. Independent matrix
multiplication verifies $A^TQA=Q$ and the initial value $Q=1/15$.

For the slope functionals $u$, $v$, and $u/4-v/2$, the squared radii
on that ellipse are respectively $4/225$, $4/225$, and $1/225$.
Adding the fixed centers gives exactly

```math
0\le a_n\le4/15,\qquad
2/5\le d_n^*\le2/3,\qquad
1/5\le a_n+a_{n+1}\le1/3.
```

The zero lower endpoint for $a_n$ is not attained: its reduced
numerator is odd. Hence all eight loop digits have slopes strictly
between zero and one, including $p_n/2$. Every digit inequality
therefore produces only a finite lower bound on the real base. For an
affine digit $ab+k$ those two bounds are precisely

```math
b\ge\left\lceil-k/a\right\rceil,\qquad
b\ge\left\lceil(k+1)/(1-a)\right\rceil.
```

Intersecting these bounds over the prefix and rounding to its unique
integrality residue gives the exact legal tail. This retains all small
exceptions rather than replacing the exact domain by an asymptotic one.
The review independently reconstructs all 65 saved domains and 512
individual loop-digit bounds. It confirms the control that base two
allows one loop and fails at the second.

The supplementary identity $`P_n=q_n^2`$ is also justified for all indices.
The coefficient operator on $`(P_n,R_n,d_n)`$ and the square operator on
$`(q_n^2,q_nq_{n+1},q_{n+1}^2)`$ both satisfy

```math
M^3+3M^2-12M-64I=0.
```

The review reconstructs both operators and checks this identity exactly.
Their first three relevant values are $1,9,49$, so the corresponding
sequences agree for all indices by the common order-three recurrence.
The recurrence $`q_{n+2}=q_{n+1}-4q_n`$ preserves oddness. The identity
thus supplies another strict-positivity proof, without fitting a
formula to a finite data table.

## Infinite graph claim and its precise quantifiers

The actual graph builder was inspected. Its keys are the literal pair
of affine coordinates, carry bits, and exact domain. The only additional
canonicalization evaluates coordinates on singleton domains; there is
no quotient that identifies different rational slopes on infinite
domains.

Fix one allowed dyadic cylinder $b=\beta\pmod{2^k}$, $k\ge2$. For
every sufficiently large $n$, the hierarchy's domain lies inside this
cylinder, because $2n+4\ge k$. It is still an infinite arithmetic
progression with a finite lower endpoint. The boundary prefix and all
$n$ loop steps therefore have legal bases inside this one fixed
cylinder. Earlier prefix intersections with the cylinder are also
nonempty, since they contain these deeper legal tails.

All corresponding symbolic states are reachable in its exact graph.
Their low-coordinate slopes have distinct reduced denominators
$2^{2n+4}$, so they cannot be equal literal affine states. Their domains
are infinite, which prevents singleton evaluation from merging them.
There are consequently infinitely many distinct reachable keys in
this fixed cylinder. No finite state threshold can exhaust that queue.

This establishes infinitude of the particular exact graph representation.
It does not rule out an accelerated transition, another finite
abstraction, or an invariant treatment of the chain and its exits.
Nor does it claim every capped cylinder has the same obstruction.

The two key quantifier statements are consistent:

- For every finite prefix length, arbitrarily large integer bases make
  that prefix legal.
- For every fixed positive integer base, sufficiently long repetitions
  of this one loop are illegal.

Exchanging those quantifiers would be invalid. The limit parameter is
the 2-adic root, not a positive integer base. Other carry choices and
center acceptances remain outside this result, so the previously proved
density bound and particular-suffix center exclusions are unaffected.

## Review evidence and reproduction

Run:

```bash
python3 scripts/review_dyadic_hierarchy.py
```

The script writes `results/dyadic_hierarchy_review.json`. It verifies the
13 existing owner hash bindings, binds the reviewed sources and this
review, and records the independent algebra, all 65 domain checks,
finite root controls, and selected numeric prefixes through depth 64.
The numeric controls use the saved minimum legal base, its next member,
and base two at repetitions $0,1,2,3,8,16,32,64$. They provide additional
transcription checks; the all-index conclusions rest on the arguments
above. This review is not a proof-assistant formalization.
