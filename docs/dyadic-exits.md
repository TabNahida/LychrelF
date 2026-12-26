# All carry exits from the 2-adic prefix hierarchy

**English** · [简体中文](dyadic-exits.zh-CN.md) · [Topic index](topics.md)

## 1. Result and quantifiers

The [hierarchy theorem](dyadic-hierarchy.md) describes one repeated
`00001100` branch. This note classifies **every legal next carry edge**
at every level of that hierarchy. It is not limited to a previously
retained accepting suffix.

Let `(p_n,t_n,00001100)` be its state after n loops, with n any
nonnegative integer, and let `D_n` be its exact legal base domain. Put
`d_n=4^(n+2)` and let `r_(n+1)` be the unique root of
`8b^2+29b+38` modulo `4d_n`. Then precisely sixteen carry words can
occur on a nonempty subset of `D_n`:

```text
0 g 0 f 1 e 0 h,     e,g,f,h in {0,1}.
```

Each of the sixteen choices has an explicitly computable, unbounded
legal tail in the residue class

```math
\boxed{b\equiv r_{n+1}+d_n(e-1+2g)\pmod{4d_n}.}\qquad\text{(1)}
```

The choices of f and h affect the finite lower threshold but not this
congruence. The four pairs `(e,g)` give the four distinct lifts of the
parent residue modulo `d_n`. At a **fixed** legal integer base, e and g
are forced by parity, leaving at most four next edges. Small-base digit
constraints can remove some of these four; they are retained exactly.

This provides a finite formula for all exits of the infinite hierarchy.
It does not close the graph reached after those exits, prove a new
global rejecting base progression, or improve the earlier density bound.

## 2. Elimination of all other carry choices

Use the column convention of the
[parametric classification](parametric-core-base-classification.md):
the old bits are `(c_l,c_r,d_l,d_r,e_l,e_r,h_l,h_r)=(0,0,0,0,1,1,0,0)`.
The new bits have the corresponding primed names. All p,t and all
new column values must be integer digits between zero and b-1.

The high core digit is `H=p+b*h'_l+h'_r`. Since p is nonnegative,
`h'_l=1` would give `H>=b`. Therefore `h'_l=0`; write `h=h'_r`.

Next, if `e'_l=0`, the two y digits would be
`y_l=f_l+t+1` and `y_r=f_l+t+e'_r-b`. Nonnegativity of y_r implies
`y_l>=b+1-e'_r>=b`, a contradiction. Hence `e'_l=1`; put `e=e'_r`.
The exact sum `y_l+y_r=p` now gives

```math
F=f_l=b-t+{p-1-e\over2}.\qquad\text{(2)}
```

The high f digit is `f_r=F+b*d'_l+d'_r`. Since F is itself a
nonnegative digit, `d'_l=1` is impossible. Write `f=d'_r`, so
`f_r=F+f`. Finally, if `c'_l=1`, the z digits
`z_l=L+H-b` and `z_r=L+H+c'_r` cannot both lie in `[0,b-1]`:
`z_l>=0` forces `z_r>=b`. Thus `c'_l=0`; put `g=c'_r`.

This proves that every one of the other 240 bit assignments is
impossible, for every n and every base in `D_n`. No strict interior
assumption or omission of an extreme-digit case is used.

## 3. The sixteen exact transitions

For arbitrary e,g,f,h in `{0,1}`, define F by (2). The only possible
column values and successor state are

```math
\begin{aligned}
H&=p+h,& L&={F-g\over2}-p-h,\\
z_l&={F-g\over2},&z_r&={F+g\over2},\\
f_l&=F,&f_r&=F+f,\\
y_l&={p+1-e\over2},&y_r&={p-1+e\over2},\\
(p_{\mathrm{out}},t_{\mathrm{out}})&=(L,F+f).
\end{aligned}\qquad\text{(3)}
```

Substitution satisfies all eight original column equations. Therefore
(3), the integrality conditions, and the eight digit bounds are also
sufficient: no additional carry constraint is missing.

At a fixed integral p,t,b, integrality first forces

```math
e=1-(p\bmod2),\qquad g=F\bmod2.\qquad\text{(4)}
```

Conversely those choices make every expression in (3) integral.
The remaining f,h are free bits subject only to the digit inequalities.
For example at n=0,b=2, only `00001100` and `00011100` survive;
the other two choices on that same residue would have a negative L.
Thus “exactly four successors at every legal base” is false.

Let the usual next self-loop coordinates be

```math
p^*={-3p-2t+2(b-1)\over4},\qquad
t^*={p-2t+2(b-1)\over2}.
```

Then (3) also reads

```math
L=p^*+{1-e-2g\over4}-h,\qquad
F=t^*+{1-e\over2}.\qquad\text{(5)}
```

All sixteen outgoing maps consequently share the same two slopes in b;
they differ by explicit bounded constants and carry bits. This is a
useful exact representation of the first exit, without merging states
that may have different later behavior.

## 4. Exact residue classes and lower thresholds

Write `p^*=(P'b+Q')/(4d_n)` using the hierarchy recurrence. Its numerator
coefficient satisfies `P'=1 mod4`: the initial P is one modulo four,
and `P'=-3P-4R+2d_n` preserves that fact. The canonical class satisfies
`P'r_(n+1)+Q'=0 mod4d_n`. By (5), integrality of L is equivalent to

```math
P'b+Q'+d_n(1-e-2g-4h)=0\pmod{4d_n}.
```

Every b in the parent domain is a lift of its residue modulo d_n.
Because `P'=1 mod4`, this is exactly (1). The term involving h
vanishes modulo `4d_n`; f does not enter the equation. Integrality of
L also forces F integral, since `F=2(L+p+h)+g`, and then forces both
y digits integral. Thus this one congruence is sufficient for all eight
digit integrality conditions.

The hierarchy norm proves the following slope bounds for every n:

```text
H and the y digits:   0 < slope(p_n) <= 4/15, or half this slope;
L:                   0 < slope(p_(n+1)) <= 4/15;
F and F+f:           2/5 <= slope(t_(n+1)) <= 2/3;
the z digits:        1/5 <= slope(t_(n+1))/2 <= 1/3.
```

The additive constants in (3) do not affect these bounds. In particular
every digit has slope strictly between zero and one. For a digit
`a*b+c`, its two inequalities are precisely the lower bounds

```math
b\ge\max\left(\left\lceil{-c\over a}\right\rceil,
\left\lceil{c+1\over1-a}\right\rceil\right).\qquad\text{(6)}
```

Take the maximum of these eight bounds and the parent minimum, and
round up to residue (1). This is the **exact** least legal base for
that edge. There is no upper bound. Consequently all sixteen choices
have an unbounded legal tail for every n, proving the quantifiers in
Section 1 rather than extrapolating them from sampled layers.

## 5. Center conditions and bounded suffix reconnaissance

An odd center at the hierarchy state itself requires

```math
p=4t-2(b-1),\qquad 0\le2t+1-b<b.\qquad\text{(7)}
```

The only outgoing edge whose carries can form an even center is
`00001100`: the center symmetry forces `g=f=h=0,e=1`. Its additional
condition `L=H` becomes

```math
7p+2t=2(b-1).\qquad\text{(8)}
```

These are exact all-n reductions, not a claimed all-n solution of their
integer-base equations. The certificate also explores all carry choices
for a suffix of at most five edges after each hierarchy level `0<=n<=8`.
It retains exact base domains, with no base cutoff and no state cap.
State/domain duplicates retain one path, which preserves existential
acceptance but does not count all words or derivations.

The resulting accepting bases are only 2 and the already known 27026.
At n=0, the latter has the five-edge suffix

```text
01001001,11010010,10110001,00110111,00111111.
```

At levels 2 through 8 there is no accepting suffix within the five-edge
bound. The n=0 frontier sizes are `1,16,64,262,1031,4122`; at n=1 they
are `1,16,66,258,1034,4118`; at each inspected n from 2 through 8 they
are `1,16,64,256,1024,4096`. These finite statements do not assert that
the pattern continues at larger n or larger suffix depths.

## 6. Failed simplifications and remaining work

The former single-loop analysis might suggest treating the other three
base-residue lifts as immediate rejection. That would be false: each
lift supports four unbounded edge families. Likewise, the f,h offsets
cannot simply be dropped. They change the actual next carries and
finite digit domains; the b=2 example already distinguishes them.

An inspection of two and three outgoing edges also rules out retaining
only a single common slope pair after the first exit. For n=2, the first,
second, and third successor layers have respectively 1,4,16 distinct
slope pairs. A single affine trajectory with bounded constant offsets
is therefore insufficient for arbitrary suffixes. The second layer has
p slopes `65/4096,1089/4096,2113/4096,3137/4096`, for example.

The all-n first-edge classification is complete. An all-n classification
of arbitrary exit suffixes, or a finite quotient preserving center
acceptance, remains open here. The finite suffix controls are intended to
make that next problem precise, not to replace it with a larger old cap.

## 7. Reproduction and independent checks

```bash
python3 scripts/probe_dyadic_exits.py
python3 scripts/validate_dyadic_exits.py
```

The producer saves the sixteen exact domains at 65 hierarchy levels
(n=0 through 64), the separately bounded suffix frontiers, and complete
integer witnesses for every retained acceptance. The validator checks
all 256 original carry assignments at each saved hierarchy state using
independent Fraction arithmetic, not the exit normal form. It separately
re-enumerates the bounded suffix frontiers using the original exhaustive
carry solver rather than the producer's eliminated solver. It compares
complete state/domain fingerprints and accepting bases, replays every
stored accepting path, and checks the resulting literal core returns by
independent integer arithmetic. These are finite arithmetic controls for
the analytic all-n proof above; they are not its quantifier argument.
