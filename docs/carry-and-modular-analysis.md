# Carry structure and modular constraints

**English** · [简体中文](carry-and-modular-analysis.zh-CN.md) · [Topic index](topics.md)

This note records independently derived facts about reverse-and-add. The one-step criteria below are proved equivalences. They do not, by themselves, establish a forward-invariant set that avoids palindromes forever. Finding and proving such a set remains a separate task.

These derivations are not presented as novel discoveries. A related public project is [196-carry-asymmetry](https://github.com/nkc-daiki/196-carry-asymmetry). That repository is a non-authoritative comparison source; the arguments here do not rely on its claims, correctness, completeness, or priority.

## Definitions and digit convention

Fix an integer base `b >= 2`. For a positive integer `n`, let

```math
n=\sum_{i=0}^{L-1}a_i b^i,\qquad
0\le a_i<b,\qquad a_{L-1}>0.
```

Indices run from the least significant digit to the most significant digit. The numerical reversal is

```math
R_b(n)=\sum_{i=0}^{L-1}a_{L-1-i}b^i,
\qquad T_b(n)=n+R_b(n).
```

An input ending in zero is allowed. Its reversed digit string has leading zeros, which contribute zero to the numerical reversal.

Define the symmetric pair sums, carries, and output digits by

```math
s_i=a_i+a_{L-1-i}=s_{L-1-i},\qquad c_0=0,
```

```math
c_{i+1}=\left\lfloor\frac{s_i+c_i}{b}\right\rfloor,
\qquad d_i=s_i+c_i-bc_{i+1}.
```

Because `0 <= s_i <= 2b-2`, every carry belongs to `{0,1}`. If `c_L=0`, the output has `L` digits. If `c_L=1`, its most significant additional digit is `d_L=1`, and it has `L+1` digits. The distinction changes which digits must be compared when testing for a palindrome.

## A complete criterion when the length does not increase

**Proposition.** If `c_L=0`, then `T_b(n)` is a palindrome if and only if every carry is zero. Equivalently, every pair sum satisfies `s_i < b`.

**Proof of necessity.** Compare the outermost output digits:

```math
d_0=s_0-bc_1,\qquad d_{L-1}=s_0+c_{L-1}.
```

Their equality gives `b c_1 + c_{L-1}=0`. Nonnegative carries therefore give `c_1=c_{L-1}=0`.

More generally, suppose the already established boundary carries are `c_i=c_{L-i}=0`. Comparing positions `i` and `L-1-i` gives

```math
s_i-bc_{i+1}=s_i+c_{L-1-i},
```

so `c_{i+1}=c_{L-1-i}=0`. Induction from the outside to the center proves that all carries are zero, including the possible central carry.

**Proof of sufficiency.** With every carry zero, `d_i=s_i=s_{L-1-i}=d_{L-1-i}`. Conversely, starting with `c_0=0`, the inequalities `s_i<b` force all subsequent carries to remain zero. This proves both equivalences.

The assumption of unchanged length is essential. For example, in decimal `56+65=121` is a palindrome despite having carries.

## A complete criterion when the length increases, for bases at least three

**Proposition.** Suppose `b >= 3` and `c_L=1`. Then `T_b(n)` is a palindrome if and only if

```math
s_0=b+1\quad\text{and}\quad s_i\in\{0,b+1\}
\quad\text{for every }i.
```

### Necessity, including the induction algebra

The new leading digit is `d_L=1`. A palindrome therefore requires `d_0=1`, giving

```math
s_0=1+bc_1\in\{1,b+1\}.
```

The possibility `s_0=1` is excluded because symmetry and the final carry would imply

```math
1=c_L=\left\lfloor\frac{s_{L-1}+c_{L-1}}b\right\rfloor
=\left\lfloor\frac{1+c_{L-1}}b\right\rfloor=0,
```

where `b >= 3` is used. Consequently `s_0=b+1` and `c_1=c_L=1`. This also handles length one: the required equation is then simply `2a_0=b+1`.

For the induction step, let `1 <= i <= L-1` and assume

```math
s_{i-1}=(b+1)c_i,\qquad c_i=c_{L+1-i}.
```

The correct palindrome comparison for an `L+1` digit output is `d_i=d_{L-i}`. By symmetry of the pair sums,

```math
\begin{aligned}
d_{L-i}
&=s_{L-i}+c_{L-i}-bc_{L+1-i}\\
&=s_{i-1}+c_{L-i}-bc_i\\
&=c_i+c_{L-i}.
\end{aligned}
```

Comparing this with `d_i=s_i+c_i-bc_{i+1}` yields

```math
s_i=bc_{i+1}+c_{L-i}. \qquad\text{(1)}
```

The carry at the reflected position satisfies

```math
\begin{aligned}
c_{L-i}
&=\left\lfloor\frac{s_{L-i-1}+c_{L-i-1}}b\right\rfloor\\
&=\left\lfloor\frac{s_i+c_{L-i-1}}b\right\rfloor\\
&=c_{i+1}+
\left\lfloor\frac{c_{L-i}+c_{L-i-1}}b\right\rfloor\\
&=c_{i+1}.
\end{aligned}
```

The final floor is zero because its numerator is at most two and `b >= 3`. Equation (1) now gives

```math
s_i=(b+1)c_{i+1},\qquad c_{i+1}=c_{L-i},
```

which is exactly the next induction hypothesis. Thus every pair sum is either zero or `b+1`.

### Sufficiency

Write `s_i=(b+1)e_i`, where `e_i` belongs to `{0,1}`. The assumptions imply

```math
e_0=e_{L-1}=1,\qquad e_i=e_{L-1-i}.
```

When `e_i=0`, the next carry is zero regardless of the incoming carry. When `e_i=1`, the next carry is one regardless of the incoming carry, since

```math
b\le b+1+c_i\le b+2<2b.
```

Hence `c_{i+1}=e_i`. Set `e_{-1}=e_L=0`. All output digits, including the new leading digit, can then be written as

```math
d_i=e_i+e_{i-1}\qquad (0\le i\le L).
```

Symmetry of the `e_i` gives `d_i=d_{L-i}`. The endpoints are one, and all the digits belong to `{0,1,2}`, which are valid digits for `b >= 3`. The output is therefore an `L+1` digit palindrome.

### Consequences and examples

For `b >= 3`, combining the two propositions gives a complete one-step criterion:

```math
T_b(n)\text{ is palindromic}
\quad\Longleftrightarrow\quad
\left[\forall i,\ s_i<b\right]
\ \text{or}\;
\left[s_0=b+1\ \text{and}\ \forall i,\ s_i\in\{0,b+1\}\right].
```

The first alternative has unchanged length; the second has increased length.

- Decimal `182+281=463` has an internal carry but no length increase, so it is not a palindrome.
- Decimal `56+65=121` has pair sums `(11,11)` and satisfies the increasing-length criterion.
- Decimal `506+605=1111` has pair sums `(11,0,11)` and satisfies the criterion.
- Decimal `596+695=1291` has pair sums `(11,18,11)` and fails it.
- An increasing-length palindrome in a base at least three can contain only the digits zero, one, and two.
- In an even base, an odd-length input that produces an increasing-length palindrome must have middle digit zero: its central pair sum is even, whereas `b+1` is odd.
- A one-digit input produces an increasing-length palindrome exactly when `b` is odd and its digit is `(b+1)/2`.

As an implementation check, `python3 scripts/check_carry_criteria.py` enumerates 457,798 realizable symmetric pair-sum signatures in bases 2 through 12 and input lengths 1 through 7. Of these, 58 binary increasing-length signatures are excluded from the specialized criterion, leaving 457,740 applicable checks. One canonical digit realization of each signature suffices because carries and output digits depend only on the pair sums. The result is saved in `results/carry_criteria_checks.json`. This finite verification checks the implementation; the proofs above establish the universal statements.

### Counting inputs that produce an increasing-length palindrome

The criterion also gives an exact count of such inputs, without enumerating them. For a mirrored pair of digits whose sum is `b+1`, there are `b-2` ordered choices: the first digit can be any of `2,...,b-1`, and the other digit is determined. A pair with sum zero has only the choice `(0,0)`.

The outer pair must have sum `b+1`, contributing `b-2` choices. Each remaining mirrored pair contributes `1+(b-2)=b-1` choices. Thus, for `b >= 3`:

- At even input length `L=2k`, with `k >= 1`, the count is `(b-2)(b-1)^(k-1)`.
- At odd input length `L=2k+1`, with `k >= 1`, multiply that count by two if `b` is odd, and by one if `b` is even. The center digit is zero, or additionally `(b+1)/2` when that is an integer.
- At input length one, the count is one for odd `b` and zero for even `b`.

These are counts of input integers of a fixed length whose next value is an increasing-length palindrome. They are not counts of eventual palindrome trajectories or of Lychrel numbers.

## Why binary increasing-length outputs require a separate case

The increasing-length proof uses `b >= 3` twice. In base two, `1+c_{L-1}` can reach the base, and the sum of two carries can also reach the base. Those steps cannot be reused.

For example,

```math
110_2+011_2=1001_2.
```

Its least-significant-first pair sums are `(1,2,1)` and its carries are `(0,0,1,1)`. It is a palindrome with increased length, but the pair sums are not in `{0,3}`. The general digit-and-carry formulas remain valid in binary; the specialized increasing-length criterion does not.

## Carry propagation as a finite transformation system

For one pair sum `s`, define its action on an incoming carry by

```math
f_s(c)=\left\lfloor\frac{s+c}{b}\right\rfloor,
\qquad c\in\{0,1\}.
```

There are exactly three possible transformations:

| Pair sum | Transformation | Meaning |
| --- | --- | --- |
| `0 <= s <= b-2` | `f_s(c)=0` | Force the outgoing carry to zero |
| `s=b-1` | `f_s(c)=c` | Propagate the incoming carry |
| `b <= s <= 2b-2` | `f_s(c)=1` | Force the outgoing carry to one |

Encode a map as `f(c)=g OR (p AND c)`. The three maps correspond to `(g,p)=(0,0),(0,1),(1,0)`. If `f_1` is applied first and `f_2` second, their composition has encoding

```math
(g_2,p_2)\circ(g_1,p_1)
=\bigl(g_2\lor(p_2\land g_1),\ p_2\land p_1\bigr).
```

Composition is associative because it is ordinary function composition. A block of any length therefore has one of the same three carry transformations. Prefix composition gives

```math
c_i=(f_{s_{i-1}}\circ\cdots\circ f_{s_0})(0).
```

This supports exact parallel prefix addition and compact reasoning about repeated blocks. It does not determine the entire output digit string: the block's digits, length, and intermediate carries still matter. Equal block carry transformations alone do not establish equal reverse-and-add dynamics.

For the original `L` low output positions, a useful identity is

```math
d_i-d_{L-1-i}
=(c_i-c_{L-1-i})-b(c_{i+1}-c_{L-i}).
```

This compares reflected positions in the original width. When there is a new leading digit, the palindrome comparison instead uses positions `i` and `L-i`. Confusing these alignments produces incorrect conclusions.

Each parenthesized carry difference belongs to `{-1,0,1}`. Together with the fact that two base-`b` digits differ by at most `b-1`, the identity implies

```math
d_i-d_{L-1-i}\in\{0,1,-1,b-1,-(b-1)\}.
```

This is a useful necessary property of the original-width output digit block. In binary some members of this set coincide. The restriction alone does not establish that a trajectory avoids palindromes.

## Modular identities

Modulo `b-1`, reversal preserves the residue:

```math
R_b(n)\equiv n\pmod{b-1},\qquad
T_b(n)\equiv2n\pmod{b-1}.
```

Consequently an iterated orbit `n_{t+1}=T_b(n_t)` satisfies

```math
n_t\equiv2^t n_0\pmod{b-1}.
```

For base two, this is the trivial modulus one statement.

Modulo `b+1`, the input length matters because `b` is congruent to `-1`:

```math
R_b(n)\equiv(-1)^{L-1}n\pmod{b+1},
```

```math
T_b(n)\equiv
\begin{cases}
0 & L\text{ even},\\
2n & L\text{ odd}
\end{cases}
\pmod{b+1}.
```

Every even-length palindrome is divisible by `b+1`, as its mirrored terms cancel modulo `b+1`. There is no corresponding universal divisibility rule for odd-length palindromes.

Once an orbit processes any even-length input, every subsequent value is divisible by `b+1`: both branches of the update preserve residue zero. In the full mathematical orbit of a positive seed, such an input must eventually occur. Indeed, `T_b(n)>n`, so the orbit is unbounded; also

```math
b^{L-1}\le T_b(n)<2b^L\le b^{L+1},
```

so the length increases by at most one each step and eventually visits an even length. This statement concerns the full orbit, even when a practical search would already have stopped at a palindrome. Eventual divisibility is compatible with even-length palindromes, so it does not obstruct them.

For a general modulus, a residue alone need not determine the next residue. For example, in decimal `17` and `24` are congruent modulo seven, but their successors `88` and `66` are not congruent modulo seven. A proposed modular state machine must prove that its stored information determines, or soundly bounds, all possible successors.

## A rigorous limitation for moduli coprime to the base

**Proposition.** If `gcd(M,b)=1`, every residue class modulo `M` contains infinitely many positive base-`b` palindromes.

For `M=1` the statement is immediate. Otherwise let `t` be the multiplicative order of `b` modulo `M`. Choose an integer `k >= M` and construct a palindrome of length `2kt+1` as follows:

1. Put the digit one at exponents zero and `2kt`.
2. Select `j` of the `k-1` mirrored exponent pairs `(it,(2k-i)t)`, where `1 <= i <= k-1`, and put ones at both positions of each selected pair.
3. Put a digit `epsilon` in `{0,1}` at the central exponent `kt`.
4. Put zero at every remaining position.

All these digits are valid even in base two. Every occupied exponent is a multiple of `t`, so the resulting number is congruent to

```math
2+2j+\epsilon\pmod M.
```

As `0 <= j <= M-1` and `epsilon` ranges over `{0,1}`, these residues cover all classes modulo `M`. For odd `M`, multiplication by two is invertible; for even `M`, the choice of `epsilon` supplies both parity classes. Increasing `k` gives distinct lengths and infinitely many examples in each class.

**Scope of the limitation.** A nonempty union of complete residue classes modulo one fixed modulus coprime to `b` cannot be disjoint from all palindromes. The proposition does not rule out an argument using residue information together with length, carries, restricted digit languages, a growing modulus, or other structural constraints. It also does not assert this particular conclusion for moduli that share factors with `b`.

## What remains to be proved for a Lychrel construction

The criteria above recognize whether one addition produces a palindrome. An infinite non-palindromic orbit requires an additional induction argument. One sufficient approach is to exhibit a nonempty set `S` such that

```math
T_b(S)\subseteq S,\qquad S\cap\{\text{palindromes}\}=\varnothing,
```

and then verify that the chosen seed reaches `S` without first encountering a palindrome. A cyclic collection of parameterized families provides another way to express the same proof obligations; see [the symbolic method](symbolic-method.md).

Long computations, recurring carry patterns, and fitted block lengths are useful discovery evidence. They become proofs only after closure and non-palindromicity have been established for every allowed parameter, with all boundary cases included.
