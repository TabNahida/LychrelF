# Exact symbolic certificates for growing digit families

**English** · [简体中文](symbolic-method.zh-CN.md) · [Topic index](topics.md)

This note describes the proof behind affine run-length certificates and a mathematically justified extension to repeated words. Its purpose is to preserve the derivation and the assumptions required for soundness. A finite pattern fit proposes a family; it does not certify that family. The certification step must establish exact identities and exclude palindromes for every allowed parameter.

The method is a proof by explicit algebra and induction. An implementation using exact arithmetic is still software that can contain bugs; it is not automatically a formally verified theorem-prover kernel. The arguments and examples are not claims of novel discovery.

## Affine run-length phases

Fix an integer base `b >= 2` and a nonnegative integer parameter `m`. A phase is a most-significant-first run-length encoding

```math
F(m)=d_1^{\,u_1+v_1m}d_2^{\,u_2+v_2m}\cdots
d_r^{\,u_r+v_rm}.
```

Here exponentiation of a digit denotes repetition, not arithmetic powering. Require:

- `0 <= d_i < b`, with `d_1 != 0`;
- adjacent run digits are different;
- every `u_i` is a positive integer;
- every `v_i` is a nonnegative integer;
- the lists of digits, initial lengths, and growth rates are nonempty and have equal length.

These conditions make every instantiated word a positive canonical base-`b` representation. No run disappears at a future parameter, and the run decomposition remains unique. A trailing zero is allowed.

Introduce

```math
q=b^m.
```

The numerical value of a run consisting of `u+vm` copies of digit `d` is

```math
d\frac{b^{u+vm}-1}{b-1}
=d\frac{b^u q^v-1}{b-1}.
```

It is a polynomial in `q` with exact rational coefficients. Its values at `q=b^m` are integers.

## Exact concatenation and reversal

Suppose a prefix has value polynomial `P(q)`. Appending the run `d^(u+vm)` gives

```math
P_{\mathrm{new}}(q)
=P(q)b^u q^v+d\frac{b^u q^v-1}{b-1}. \qquad\text{(1)}
```

Starting from the zero polynomial and applying (1) for each run constructs the phase polynomial exactly.

One can instead use integer coefficients throughout by storing `Q=(b-1)P`:

```math
Q_{\mathrm{new}}(q)
=Q(q)b^u q^v+d(b^u q^v-1).
```

Both representations are exact. Rational coefficients must use rational arithmetic, not floating-point approximations. Checking coefficients modulo a finite set of primes alone is insufficient unless a separate coefficient bound makes that check conclusive.

To construct the reversal polynomial `R(q)`, reverse the run order, keeping each run's digit and length together, and apply the same concatenation rule. Reversing a constant-digit run leaves that run unchanged. If the original word ends in zero, the reversed expression begins with a zero run; evaluating it numerically correctly discards the leading zeros. The original phase must still have a nonzero leading digit, so its canonical numerical reversal is represented faithfully.

For every integer `m >= 0`, the polynomials therefore satisfy

```math
P(b^m)=\mathrm{value}_b(F(m)),\qquad
R(b^m)=R_b(P(b^m)).
```

## Multi-phase closure proves infinitely many transitions

Let `F_0(m),...,F_{p-1}(m)` be a nonempty ordered list of phases, with corresponding value polynomials `P_j` and reversal polynomials `R_j`. Verify the identities

```math
P_j(q)+R_j(q)=P_{j+1}(q)
\qquad (0\le j<p-1), \qquad\text{(2)}
```

```math
P_{p-1}(q)+R_{p-1}(q)=P_0(bq). \qquad\text{(3)}
```

These must be polynomial identities: after collecting equal powers, every coefficient of the difference must be exactly zero.

The substitution in (3) is `q -> bq`, because

```math
b^{m+1}=b\,b^m.
```

It is not `q -> q+1`. In sparse coefficient form, substitution multiplies the coefficient of `q^k` by `b^k`.

Evaluating (2) and (3) at `q=b^m` proves

```math
T_b(F_j(m))=F_{j+1}(m),\qquad
T_b(F_{p-1}(m))=F_0(m+1),
```

where the notation identifies a canonical digit word with its numerical value. Canonicality ensures that numerical equality also identifies the next digit representation. Induction now covers every phase of every future cycle; no finite sample is used in that induction.

If every growth rate were zero, these identities would describe a finite positive cycle, which is impossible because `T_b(n)>n` for `n>0`. Requiring at least one growing run is a useful explicit structural check, although strict increase already excludes a genuinely constant positive cycle.

## Non-palindromicity for every affine parameter

Canonical run-length encodings are unique. Therefore a phase is a palindrome exactly when its run-digit sequence is symmetric and every mirrored pair of run lengths is equal.

If the run-digit sequence is asymmetric, the phase is non-palindromic for every parameter. Otherwise each mirrored pair produces the equation

```math
(u_i-u_{r+1-i})+(v_i-v_{r+1-i})m=0. \qquad\text{(4)}
```

All these equations must hold at the same nonnegative integer `m` for a palindrome to occur. The central run, when present, adds no constraint. Solve the equations exactly:

1. A zero slope with a nonzero constant makes the system inconsistent. The phase is always non-palindromic.
2. A nonzero slope gives one rational root. A negative or nonintegral root excludes a palindrome at every allowed parameter.
3. Two different rational roots make the simultaneous system inconsistent.
4. If every equation is identically zero, the phase is a palindrome for every parameter and must be rejected.
5. Otherwise, if every nontrivial equation has the same nonnegative integer root, the phase becomes a palindrome at that parameter and must be rejected.

This is a complete decision procedure for affine run lengths under the stated canonicality assumptions. It is not enough to check the equations at the parameters observed in a search.

For example, `1^(m+1) 0 1^1000001` is initially non-palindromic but becomes a palindrome at `m=1000000`. Other important boundary cases are a negative root, a half-integral root, conflicting roots from different mirrored pairs, and a system of identically zero equations.

## Connecting a family to a particular seed

A family certificate and a seed certificate are different claims. The family result proves equations (2) and (3), plus non-palindromicity of every phase, for all `m >= 0`. It does not show that any particular requested seed enters that family.

For a seed `n_0`, verify a finite prefix exactly:

```math
n_{t+1}=T_b(n_t),\qquad 0\le t<r.
```

Check that every state from `n_0` through `n_r` is non-palindromic, and check exact equality

```math
n_r=F_0(0).
```

The family identities then prove, by induction,

```math
T_b^{\,r+pm+j}(n_0)=F_j(m)
\qquad(m\ge0,\ 0\le j<p).
```

The finite prefix and the certified infinite tail together prove that this seed never reaches a palindrome. The entry step must be a nonnegative integer. Neither a hash match nor matching a few boundary digits is enough to establish entry.

If a seed instead enters `F_0(m_0)` for an integer `m_0 >= 0`, the family can be reanchored by replacing every `u_i` by `u_i+v_i m_0`. The new parameter starts at zero, and the same kind of proof applies. A verifier that only accepts entry at parameter zero must perform this reanchoring explicitly; it must not silently assume it.

This project uses a conservative seed check that also rejects an initially palindromic seed. That convention should be stated when comparing definitions that count only positive iteration numbers.

## Extension from constant-digit runs to repeated words

The same algebra applies to a fixed word repeated an affine number of times. This section specifies the proof rule and its obligations, implemented in `lychrelf/blocks.py`. Discovery in `lychrelf/block_patterns.py` remains a separate bounded heuristic.

Let `U` be a fixed base-`b` word of width `ell >= 1`, including any zeros within that fixed width. Let `K` be its numerical value. Repeating `U` exactly `u+vm` times, with integers `u >= 1` and `v >= 0`, gives

```math
\begin{aligned}
\mathrm{value}_b(U^{u+vm})
&=K\sum_{h=0}^{u+vm-1}b^{\ell h}\\
&=K\frac{b^{\ell(u+vm)}-1}{b^\ell-1}\\
&=K\frac{b^{\ell u}q^{\ell v}-1}{b^\ell-1}.
\end{aligned}
\qquad\text{(5)}
```

For a phase assembled from such segments, append a segment by multiplying the existing prefix polynomial by its length factor `b^(ell*u) q^(ell*v)` and adding (5). Denominators depend only on fixed word widths and the fixed base, so all coefficients remain exact rationals.

Each constituent word and repetition count must remain fixed in form as `m` varies. The complete phase's first digit must be nonzero for every parameter. Internal words may begin with zero; their fixed widths must be retained during concatenation.

To reverse a phase, reverse the segment order and replace each fixed word `U` with its digit reversal, retaining the same width and repetition count:

```math
\mathrm{reverse}(U^k)=\mathrm{reverse}(U)^k.
```

For example, reversing the width-two word `10` gives the width-two word `01`, whose numerical value is one but whose width is still two. Dropping that width before repeating or concatenating would produce an incorrect reversal polynomial.

Phase closure still uses equations (2) and (3). Unlike canonical digit runs, repeated-word segments need not have a unique decomposition, so mirrored segment signatures alone are not a complete palindrome test.

## A complete polynomial test for palindromes in repeated-word families

For any canonical phase with exact value and reversal polynomials, define

```math
D(q)=P(q)-R(q).
```

At parameter `m`, the word is a palindrome exactly when `D(b^m)=0`. The canonical leading-digit assumption is essential to this equivalence.

If `D` is the zero polynomial, every parameter gives a palindrome and the phase must be rejected. If `D` is a nonzero constant, no parameter gives a palindrome.

Otherwise, write

```math
D(q)=a_dq^d+\sum_{i=0}^{d-1}a_iq^i,
\qquad d\ge1,\ a_d\ne0.
```

Let

```math
S=\sum_{i=0}^{d-1}|a_i|,
\qquad
B=2+\left\lceil\frac{S}{|a_d|}\right\rceil.
\qquad\text{(6)}
```

The coefficients, the sum, and the ceiling must all be calculated exactly. This is a conservative dominant-term root bound. For any real `q >= B`, we have `q >= 1` and `q > S/|a_d|`, so

```math
\left|\sum_{i=0}^{d-1}a_iq^i\right|
\le S q^{d-1}
<|a_d|q^d.
```

The leading term cannot be cancelled. Consequently `D(q) != 0` for every `q >= B`.

Only finitely many parameters remain to be checked:

```math
q=b^m<B,\qquad m\in\mathbb Z_{\ge0}.
```

Enumerate these values exactly by starting at `q=1` and repeatedly multiplying by `b` while `q<B`; evaluate `D(q)` using exact arithmetic. If any evaluation is zero, reject the phase and report the corresponding parameter. If all are nonzero, the bound proves non-palindromicity at every remaining parameter. The boundary `q=B` is covered by the strict dominant-term inequality above.

This finite check is a proof because equation (6) establishes that no unchecked parameter can be a root. A computation cap without a completed root argument is not a proof: if the required enumeration exceeds available resources, the result must remain unverified.

The affine mirror-equation method is usually cheaper when applicable. The polynomial method extends to more general repeated-word descriptions without depending on their decomposition being unique.

## Family descriptions and trajectory equivalence

The following distinctions prevent overcounting or overstating search results:

- A verified ordered collection of phases describes one forward orbit from `F_0(0)`, because its identities visit every `F_j(m)` in a fixed order.
- Two different seeds can enter the same eventual trajectory. They remain different seed integers, but they do not supply independent eventual orbit structures.
- Exact equality of a state from each of two trajectories proves that all later states coincide, because reverse-and-add is deterministic in a fixed base.
- Equal observed periods, equal growth vectors, or similarly shaped run signatures do not prove that two families describe the same trajectory. An exact phase and parameter alignment must be established.
- Equal numerical seeds in different bases do not identify the same dynamical system: the reversal operator depends on the base.

Families may be equivalent after a parameter shift, a change of entry phase, or a different word decomposition. Such equivalence is an additional algebraic claim. It should be proved before merging discoveries into one family class.

## Failure modes that must not produce a certificate

The following conditions invalidate a claimed proof or leave it incomplete:

- Inferring closure from a finite number of fitting or held-out samples.
- Accepting approximate polynomial equality or unbounded modular spot checks.
- Using `q -> q+1` at the end of a cycle.
- Allowing a leading zero in a phase without accounting for the resulting change in canonical reversal.
- Allowing run lengths to become zero or negative while retaining a fixed canonical run signature.
- Checking mirrored affine lengths independently without requiring a common parameter.
- Ignoring a future integral palindrome parameter because it lies beyond the search horizon.
- Dropping fixed word width when reversing a word with a zero suffix.
- Stopping the root-bound enumeration early and treating the unchecked region as safe.
- Certifying a seed without checking its entire finite entry prefix and exact entry value.

A verifier may conservatively reject families outside its supported language. Such rejection is not evidence that a seed eventually reaches a palindrome, and failure to fit a family is not evidence that no proof structure exists.
